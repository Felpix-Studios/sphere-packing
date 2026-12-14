// guard4 DIRECTORY FIRST END traverses roots [FIRST, END) in one process.
// The caller compares the decision bytes and per-root index with the witness.
#include "../exception_control.hpp"
#include "engine.hpp"
#include "l4_arb.hpp"
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <sys/stat.h>
#include <thread>
#include <vector>

using namespace l4;
    thread_local unsigned scale_warning=0;
thread_local int disposition=0;
#include <cfenv>

namespace {

struct Box { double lo[6], hi[6]; };

enum { C_SYM, C_OUT, C_U, C_W, C_W0, C_TH, C_V, C_RESID, C_SPLIT, C_COLLAPSE, C_ARB, C_N };

struct Opts {
    double wmin = -1;
    long cap = -1;
    int p = 0;
    bool sym = false;
    bool faithful = false;   // --faithful: gradient exactly as c4_cell.grad (six frames, no early exit)
    int threads = 1;
    std::string stop_path, roots_path;
    std::string dump_path;   // --dump FILE: write the leaves of kind TH, V, U, W and collapse (audit; see audit/verify_leaves.py)
};

// One recorded leaf for the audit dump. kind is a C_* code, e the edge that closed it (-1 if unknown; for a collapse
// the bit mask of collapsed edges), m the margin that closed it (Glo, lower bound of g(c) - slack, Fu_hi or Fu_lo).
struct Leaf { int kind, e; double m; double lo[6], hi[6]; };

struct Local {
    std::vector<Box> stack;
    long cnt[C_N] = {};
    double rlo[6], rhi[6];
    double minV = PINF;
    double t_thin = 0, t_grad = 0, t_fg = 0, t_arb = 0;   // seconds spent in each engine (profiling only)
    long n_grad_edges = 0, n_skip = 0;
    std::vector<Leaf> leaves;                             // only filled when --dump is given
    Local() { for (int k = 0; k < 6; ++k) { rlo[k] = PINF; rhi[k] = NINF; } }
};

struct Shared {
    std::mutex m;
    std::condition_variable cv;
    std::vector<Box> pool;          // boxes any thread may take (the roots, then work given away)
    int idle = 0, nthreads = 1;
    bool done = false;
    std::atomic<int> idle_hint{0};
    std::atomic<long> nb{0};        // boxes taken for processing
    std::atomic<bool> halt{false};  // cap reached, stop file seen, or error
    std::atomic<bool> stopped{false};
    std::atomic<bool> error{false};
    std::string errmsg;
};

bool sym_prune(const Box& b) {
    for (int k = 1; k < 6; ++k) if (b.hi[0] < b.lo[k]) return true;
    return (b.hi[1] < b.lo[2]) || (b.hi[1] < b.lo[3]) || (b.hi[1] < b.lo[4]);
}

const int TRI4[4][3] = {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}};
bool tri_prune(const double* Dlo) {
    bool bad = false;
    for (auto& t : TRI4) {
        double a = Dlo[t[0]], b = Dlo[t[1]], c = Dlo[t[2]];
        double f = 2.0 * (a * b + b * c + c * a) - a * a - b * b - c * c;
        bad = bad || (a * b * c > 2.0 * f * (1 + 1e-9) + 1e-9);
    }
    return bad;
}

void record(Local& L, int kind, int e, double m, const Box& b) {
    Leaf x;
    x.kind = kind; x.e = e; x.m = m;
    for (int k = 0; k < 6; ++k) { x.lo[k] = b.lo[k]; x.hi[k] = b.hi[k]; }
    L.leaves.push_back(x);
}

// One box. Leaves are counted in L; children are pushed on L.stack.
void process(const Box& b, const Opts& o, Local& L) {
    double w[6], hmax = NINF;
    for (int k = 0; k < 6; ++k) { w[k] = b.hi[k] - b.lo[k]; hmax = nmax(hmax, b.hi[k]); }
    int amax = 0;                                              // numpy argmax: first index of the maximum
    double wmax = w[0];
    for (int k = 1; k < 6; ++k) if (w[k] > wmax) { wmax = w[k]; amax = k; }
    // numpy argmax/max with NaN: a NaN width would make Python's split choose the NaN index; roots are checked
    // finite on input and children are midpoints of finite numbers, so widths are finite here.
    if (o.sym && sym_prune(b)) { L.cnt[C_SYM]++; return; }
    if (tri_prune(b.lo)) { disposition='t'; L.cnt[C_OUT]++; return; }
    if (hmax == 4.0) { L.cnt[C_W0]++; return; }               // the single point T_reg
    {
        auto q0 = std::chrono::steady_clock::now();
        ThinOut t = thin_lower(b.lo, b.hi, o.p, o.faithful);
        L.t_thin += std::chrono::duration<double>(std::chrono::steady_clock::now() - q0).count();
        bool o1 = (t.Phi <= 0 && isfin(t.Phi)) || (t.PThi <= 0 && isfin(t.PThi));
        if (o1) { L.cnt[C_OUT]++; return; }
        if (t.ok && isfin(t.Glo) && t.Glo > 0) {
            L.cnt[C_TH]++;
            if (!o.dump_path.empty()) record(L, C_TH, -1, t.Glo, b);
            return;
        }
    }
    GradEdge ge[6];
    bool pos[6] = {}, allreg = true;
    {
        auto q0 = std::chrono::steady_clock::now();
        struct Acc { double& t; std::chrono::steady_clock::time_point q; ~Acc() { t += std::chrono::duration<double>(std::chrono::steady_clock::now() - q).count(); } } acc{L.t_grad, q0};
        auto decide = [&](const GradEdge& x, bool& neg, bool& ps, bool& reg) {
            bool fin_r = isfin(x.Fu_lo) && isfin(x.Fu_hi);
            bool fin_f = isfin(x.Phi_lo) && isfin(x.Phi_hi);
            neg = (!x.bad_reg && fin_r && x.Fu_hi < 0) || (!x.bad_flat && fin_f && x.Phi_hi < 0);
            ps = (!x.bad_reg && fin_r && x.Fu_lo > 0) || (!x.bad_flat && fin_f && x.Phi_lo > 0);
            reg = !x.bad_reg && fin_r;
        };
        if (o.faithful) {        // Python order: all six edges in the frames of c4_cell.PERMS, U before W
            grad_all_faithful(b.lo, b.hi, o.p, ge);
            L.n_grad_edges += 6;
            bool neg[6], reg[6], anyU = false, anyW = false;
            for (int e = 0; e < 6; ++e) {
                decide(ge[e], neg[e], pos[e], reg[e]);
                anyU = anyU || neg[e];
                anyW = anyW || (pos[e] && b.lo[e] > 4.0);
                allreg = allreg && reg[e];
            }
            if (anyU) { for(int e=0;e<6;e++)if(neg[e]){disposition='A'+e;break;} L.cnt[C_U]++; return; }
            if (anyW) { for(int e=0;e<6;e++)if(pos[e]&&b.lo[e]>4.){disposition='I'+e;break;} L.cnt[C_W]++; return; }
        } else {                 // single pass, stop at the first edge that closes the box
            Grad G(b.lo, b.hi, o.p);
            for (int e = 0; e < 6; ++e) {
                ge[e] = G.edge_fast(e);
                L.n_grad_edges++;
                bool neg, reg;
                decide(ge[e], neg, pos[e], reg);
                if (neg) {                                      // dg/dD_e < 0 on the box
                    L.cnt[C_U]++;
                    if (!o.dump_path.empty()) record(L, C_U, e, ge[e].Fu_hi, b);
                    return;
                }
                if (pos[e] && b.lo[e] > 4.0) {
                    L.cnt[C_W]++;
                    if (!o.dump_path.empty()) record(L, C_W, e, ge[e].Fu_lo, b);
                    return;
                }
                allreg = allreg && reg;
            }
        }
    }
    // collapse: positive derivative, lower end 4, positive width
    {
        bool any = false;
        Box f = b;
        for (int e = 0; e < 6; ++e)
            if (pos[e] && b.lo[e] == 4.0 && w[e] > 0) { f.hi[e] = 4.0; any = true; }
        if (any) {
            L.cnt[C_COLLAPSE]++;
            if (!o.dump_path.empty()) {
                int mask = 0;
                for (int e = 0; e < 6; ++e) if (pos[e] && b.lo[e] == 4.0 && w[e] > 0) mask |= 1 << e;
                record(L, C_COLLAPSE, mask, 0.0, b);
            }
            L.stack.push_back(f);
            return;
        }
    }
    // value test by the mean value theorem, where all six gradients are enclosed
    if (allreg) {
        double c[6], rad[6], s = 0.0;
        for (int k = 0; k < 6; ++k) {
            c[k] = 0.5 * (b.lo[k] + b.hi[k]);
            rad[k] = up(nmax(c[k] - b.lo[k], b.hi[k] - c[k]));
        }
        for (int k = 0; k < 6; ++k) {
            double mag = nmax(std::fabs(ge[k].Fu_lo), std::fabs(ge[k].Fu_hi));
            s = s + mag * rad[k];
        }
        // the float sum of six nonnegative products has relative error < 6 u; (1 + 1e-12) covers it
        double slack = s * (1 + 1e-12) + 1e-13;
        auto q0 = std::chrono::steady_clock::now();
        bool skip = float_g_skip(c, o.p, slack);                  // heuristic only: the box is split instead
        L.t_fg += std::chrono::duration<double>(std::chrono::steady_clock::now() - q0).count();
        if (skip) L.n_skip++;
        if (!skip && isfin(slack)) {
            L.cnt[C_ARB]++;
            double vlo = NINF;
            int st = -1;
            auto q1 = std::chrono::steady_clock::now();
            int vt = l4_v_test(c, o.p, slack, &vlo, &st);
            L.t_arb += std::chrono::duration<double>(std::chrono::steady_clock::now() - q1).count();
            if (vt == 1) {
                L.cnt[C_V]++;
                L.minV = nmin(L.minV, vlo);
                if (!o.dump_path.empty()) record(L, C_V, -1, vlo, b);
                return;
            }
        }
    }
    if (wmax < o.wmin) {
        L.cnt[C_RESID]++;
        for (int k = 0; k < 6; ++k) { L.rlo[k] = nmin(L.rlo[k], b.lo[k]); L.rhi[k] = nmax(L.rhi[k], b.hi[k]); }
        return;
    }
    L.cnt[C_SPLIT]++;
    disposition='0'+amax;
    double mid = 0.5 * (b.lo[amax] + b.hi[amax]);
    Box l = b, h = b;
    l.hi[amax] = mid;
    h.lo[amax] = mid;
    L.stack.push_back(l);
    L.stack.push_back(h);
}

bool file_exists(const std::string& p) { struct stat st; return !p.empty() && ::stat(p.c_str(), &st) == 0; }

static bool fp_env_ok() {
    volatile double one = 1.0, half_ulp = 0x1p-53, above = 0x1.0000000000001p-53;
    volatile double a = one + half_ulp;                 // tie: rounds to even, 1.0
    volatile double b = one + above;                    // just above the tie: rounds up to 1 + 2^-52
    volatile double c = -one - half_ulp;                // tie, negative side: -1.0
    volatile double d = -one - above;                   // -(1 + 2^-52)
    if (!(a == 1.0 && b == 1.0 + 0x1p-52 && c == -1.0 && d == -(1.0 + 0x1p-52))) return false;
    volatile double tiny = 0x1p-1022, two = 2.0;
    volatile double e = tiny / two;                     // subnormal, must not flush to 0
    volatile double eta = 0x1p-1074;
    volatile double f = eta + eta;                      // subnormal sum, must not read as 0
    return e == 0x1p-1023 && e > 0.0 && f == 0x1p-1073;
}

}  // namespace

// Observer for the single-world p=3 computation. Never change the reference tree.
int main(int argc,char**argv){
    auto fail4=[](const char *s){std::fprintf(stderr,"reject %s\n",s);return 2;};
    if(argc!=4||!fp_env_ok()||std::fegetround()!=FE_TONEAREST)return fail4("args or arithmetic");
    const char *control = std::getenv("D4_TEST_FENV");
    auto read=[](const char*p){
        if(!*p)return -1;
        int n=0;
        for(;*p;p++){if(*p<'0'||*p>'9'||n>4096)return -1;n=10*n+*p-'0';}
        return n;
    };
    int first=read(argv[2]),last=read(argv[3]);
    if(first<0||last<=first||last>4096)return fail4("bounds");
    const std::string d=argv[1];
    auto f=std::fopen((d+"/trace.bin").c_str(),"wbx");
    auto m=std::fopen((d+"/index.txt").c_str(),"wx");
    if(!f||!m)return fail4("create outputs");
    Opts o;o.p=3;o.faithful=true;o.sym=true;o.wmin=.001;
    long total=0;int under=0;
    for(int i=first;i<last;i++){
        if(file_exists(d+"/STOP"))return fail4("stop");
        Local L;Box b;
        for(int j=0;j<6;j++){b.lo[j]=4+((i>>(2*(5-j)))&3);b.hi[j]=b.lo[j]+1;}
        L.stack.push_back(b);unsigned long long sig=14695981039346656037ull;
        auto feed=[&](unsigned v){sig^=v;sig*=1099511628211ull;};
        std::vector<unsigned char> word;
        scale_warning=0;
        if(std::feclearexcept(FE_ALL_EXCEPT))return fail4("fenv");
        if(control) exception_control(control);
        while(!L.stack.empty()){
            if((total&4095)==0&&file_exists(d+"/STOP"))return fail4("stop");
            if(++total>25000000)return fail4("node cap");
            Box a=L.stack.back();L.stack.pop_back();
            for(int j=0;j<6;j++){
                double x=a.lo[j]*1024,y=a.hi[j]*1024;
                if(!(4096<=x&&x<=y&&y<=8192&&(int)x==x&&(int)y==y))return fail4("endpoint");
                feed((unsigned)x);feed((unsigned)y);
            }
            long before[C_N];for(int j=0;j<C_N;j++)before[j]=L.cnt[j];
            auto sz=L.stack.size();disposition=0;
            process(a,o,L);
            int k=-1;
            for(int j=0;j<C_ARB;j++)if(L.cnt[j]!=before[j]){
                if(k!=-1||L.cnt[j]!=before[j]+1)return fail4("count");
                k=j;
            }
            if(k<0||k==C_RESID)return fail4("kind");
            static const char code[]="souwZTV?bc";
            int x=code[k];
            if(k==C_OUT&&disposition)x=disposition;
            else if(k==C_SPLIT)x=disposition;
            else if(k==C_COLLAPSE){
                if(sz+1!=L.stack.size())return fail4("unary");
                x=128;
                for(int j=0;j<6;j++)if(L.stack.back().hi[j]<a.hi[j])x|=(1<<j);
                if(x==128)return fail4("empty collapse");
            }else if(k==C_U||k==C_W)x=disposition;
            if(x<=0||x>=192||L.stack.size()!=sz+(k==C_SPLIT?2:(k==C_COLLAPSE)))return fail4("child or kind code");
            word.push_back((unsigned char)x);
        }
        int flags=std::fetestexcept(FE_UNDERFLOW|FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO);
        if(scale_warning||(flags&~FE_UNDERFLOW)||std::fegetround()!=FE_TONEAREST){
            std::fprintf(stderr,"root %d guard %u flags %d\n",i,scale_warning,flags);return fail4("floating guard");
        }
        under+=!!flags;
        if(L.cnt[C_ARB]!=L.cnt[C_V]||(L.cnt[C_V]&&!(L.minV>0)))return fail4("Arb V");
        if(std::fwrite(word.data(),1,word.size(),f)!=word.size())return fail4("trace");
        if(std::fprintf(m,"%d %zu %llu %d %.17g",i,word.size(),sig,!!flags,L.cnt[C_V]?L.minV:0)<0)return fail4("index");
        for(long cnt:L.cnt)if(std::fprintf(m," %ld",cnt)<0)return fail4("counts");
        if(std::fputs("\n",m)<0||std::fflush(f)||std::fflush(m))return fail4("flush");
        if(i%40==0||word.size()>50000||i==last-1){
            std::printf("monitor %d %ld nodes %d underflow roots\n",i+1,total,under);std::fflush(stdout);
        }
    }
    if(std::fclose(f)||std::fclose(m))return fail4("close");
    l4_arb_thread_cleanup();
    std::printf("GUARDED %d %d %ld %d\n",first,last,total,under);
    return 0;
}

