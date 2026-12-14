// Step 3 speed-up driver. Included at the end of the instrumented cover.cpp text (see build.py), so it can call the
// unchanged static functions of the production cover: sym_prune, tri_prune, native_leaves, run_task.
// Search decisions (test order, split axis) are untrusted. Every leaf is closed by an unchanged production predicate.
#include <cstdio>
#include <string>
#include <map>
namespace l5 {
void x_smear_gam(const Work &w, int slot, double s[10], double *c0, double *rem);
void x_smear_qR(const Work &w, int lane, double s[10], double *c0, double *rem);
void x_smear_P(const Work &w, int lane, double s[10], double *c0, double *rem);
void x_stage_qR(const Work &w, int slot, int lane);
void x_vq(const Work &w, int n, const double mu[4], double lo[4], double hi[4]);
void x_lin_gam(const Work &w, int slot, double *c0, double lin[10], double *high);
void x_lin_Q(int slot, double *c0, double lin[10], double *high);
void x_smear_vq(int slot, double s[10]);
}
#include "src/l5n/cover/c5u.hpp"
namespace {
constexpr int SH = 20;                      // box endpoints are integers in units of 2^-SH
struct XB {
    int32_t lo[10], hi[10];
    int32_t depth;
};
struct Pol {
    int ax = 0;        // 0 first widest (production), >0 adaptive
    int u01 = 1;       // try U01
    int grad = 1;      // try the gradient block
    int asp = 3;       // adaptive: only axes with width >= wmax / 2^asp
    int timing = 0;
    int z = 0;         // try the Z leaf with this many zphase2 calls at most
    int share = 50;    // pencil rule: target share (percent) of the long edge in the variation of P
    int zb = 3;        // slab bisection depth
    int zr = 100;      // run: slab ratio is 1 + zr/1000
    int zf = 1;        // run: fill unused lanes by halving slabs
    int zk = 30;       // run: wait hint base, percent (0 = no waiting)
    int zw = 4;        // run: largest wait
    int sm = 1;        // run: 1 = split axis from the smear of the failed slabs
    int zs = 1;        // run: 1 = halve a failed slab at the node when its u-smear is the largest
    int zp = 16;       // run: probe budget in nodes (0 = no probe)
    int zg = 0;        // run: gate, in tenths (0 = always try the new leaf)
    int zc = 4;        // run: largest back-off in levels (0 = none)
    int g = 0;         // run: 1 = use the exact emptiness leaf (kind 6)
    int zd = 2;        // run: try the new leaf only on boxes at most 2^-zd wide
    int zm = 50;       // run: children skip the probe if at least zm percent of the slabs tried here were proved
    int zn = 4;        // initial number of slabs
    int diag = 0;      // print every diag-th split node
    int vq = 0;        // try the VQ leaf (gam - mu qR > 0)
};
enum { X_SYM = 0, X_OUT, X_V, X_U01, X_F01, X_TH, X_U, X_W, X_RESID, X_SPLIT, X_COLL, X_VQ, X_Z, X_NK };
struct XStat {
    int64_t cnt[X_NK] = {};
    int64_t tries[8] = {};      // phase1, phase2, U01, F01, TH, grad, VQ
    double secs[8] = {};
    int64_t zcalls = 0;
    int64_t nodes = 0, left = 0;
    int64_t depth_leaf_sum = 0;
    int maxdepth = 0;
    int64_t axsplit[10] = {};
};
inline double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
inline void tobox(const XB &x, Box &b) {
    for (int k = 0; k < 10; k++) b.lo[k] = std::ldexp((double)x.lo[k], -SH), b.hi[k] = std::ldexp((double)x.hi[k], -SH);
    b.depth = x.depth;
    b.trace_id = 0;
}
// choose the split axis. s: sensitivity per axis (larger = split first). Only axes at least wmax / 2^asp wide and
// with an even width count.
int pick_axis(const XB &x, const double *s, int asp) {
    int32_t wmax = 0;
    int wide = 0;
    for (int k = 0; k < 10; k++) {
        int32_t w = x.hi[k] - x.lo[k];
        if (w > wmax) wmax = w, wide = k;
    }
    if (!s) return wide;
    int best = -1;
    double bs = -1;
    for (int k = 0; k < 10; k++) {
        int32_t w = x.hi[k] - x.lo[k];
        if (w < 2 || (int64_t)w << asp < wmax) continue;
        if (s[k] > bs) bs = s[k], best = k;
    }
    return best < 0 ? wide : best;
}
void xrun(l5::Work &w, const Pol &pol, std::vector<XB> &stack, int64_t cap, XStat &st) {
    XB xb[4];
    Box buf[4];
    double lo[4][10], hi[4][10];
    l5::Out out[4];
    double sq[4][10], sP[4][10], qc0[4], qrem[4];
    const bool T = pol.timing;
    auto split = [&](const XB &x, int ax) {
        XB a = x, b = x;
        int32_t mid = x.lo[ax] + (x.hi[ax] - x.lo[ax]) / 2;
        a.hi[ax] = mid, b.lo[ax] = mid;
        a.depth = b.depth = x.depth + 1;
        stack.push_back(b);
        stack.push_back(a);
        st.cnt[X_SPLIT]++;
        st.axsplit[ax]++;
    };
    auto leafx = [&](int kind, const XB &x) {
        st.cnt[kind]++;
        st.depth_leaf_sum += x.depth;
        if (x.depth > st.maxdepth) st.maxdepth = x.depth;
    };
    while (!stack.empty() && st.nodes < cap) {
        int n = 0;
        while (n < 4 && !stack.empty() && st.nodes < cap) {
            XB x = stack.back();
            stack.pop_back();
            st.nodes++;
            Box b;
            tobox(x, b);
            if (sym_prune(b)) { leafx(X_SYM, x); continue; }
            if (tri_prune(b.lo)) { leafx(X_OUT, x); continue; }
            xb[n] = x, buf[n] = b;
            n++;
        }
        if (n == 0) continue;
        for (int l = 0; l < n; l++)
            for (int k = 0; k < 10; k++) lo[l][k] = buf[l].lo[k], hi[l][k] = buf[l].hi[k];
        double t0 = T ? now() : 0;
        l5::phase1(w, n, lo, hi, 0, out);
        if (T) st.secs[0] += now() - t0;
        st.tries[0] += n;
        int slot_of[4], m = 0;
        for (int l = 0; l < n; l++) {
            if (out[l].out) { leafx(X_OUT, xb[l]); continue; }
            if (pol.ax) l5::x_smear_qR(w, l, sq[l], &qc0[l], &qrem[l]), l5::x_smear_P(w, l, sP[l], nullptr, nullptr);
            if (pol.vq) l5::x_stage_qR(w, m, l);
            l5::stage_add(w, l, lo[l], hi[l]);
            slot_of[m++] = l;
        }
        if (m == 0) continue;
        double glo[4], ghi[4];
        bool bad[4];
        t0 = T ? now() : 0;
        l5::phase2(w, 0, glo, ghi, bad);
        if (T) st.secs[1] += now() - t0;
        st.tries[1] += m;
        double sg[4][10];
        if (pol.ax)
            for (int i = 0; i < m; i++) l5::x_smear_gam(w, i, sg[i], nullptr, nullptr);
        bool vqok[4] = {}, vqs[4] = {};
        double svq[4][10];
        if (pol.vq) {
            // search: mu maximising the first-order estimate (c0 - sum |lin| - high) of gam - mu qR over mu >= 0
            double mu[4] = {}, est[4];
            bool any = false;
            for (int i = 0; i < m; i++) {
                est[i] = -INFINITY;
                if (bad[i] || (glo[i] > 0 && std::isfinite(glo[i]) && std::isfinite(ghi[i]))) continue;
                double a0, a[10], ah, b0, b[10], bh;
                l5::x_lin_gam(w, i, &a0, a, &ah);
                l5::x_lin_Q(i, &b0, b, &bh);
                auto L = [&](double u) {
                    double v = a0 - u * b0 - ah - u * bh;
                    for (int k = 0; k < 10; k++) v -= std::fabs(a[k] - u * b[k]);
                    return v;
                };
                double best = 0, bv = L(0);
                for (int k = 0; k < 10; k++) {
                    if (b[k] == 0) continue;
                    double u = a[k] / b[k];
                    if (!(u > 0) || !std::isfinite(u)) continue;
                    double v = L(u);
                    if (v > bv) bv = v, best = u;
                }
                mu[i] = best, est[i] = bv;
                if (best > 0) any = true;
            }
            if (any) {
                double vlo[4], vhi[4];
                t0 = T ? now() : 0;
                l5::x_vq(w, m, mu, vlo, vhi);
                if (T) st.secs[6] += now() - t0;
                for (int i = 0; i < m; i++) {
                    if (!(mu[i] > 0)) continue;
                    st.tries[6]++;
                    vqok[i] = !bad[i] && std::isfinite(vlo[i]) && std::isfinite(vhi[i]) && vlo[i] > 0;
                    vqs[i] = true;
                    l5::x_smear_vq(i, svq[i]);
                }
            }
        }
        for (int i = m - 1; i >= 0; i--) {     // reverse, so the first box of the batch is popped first
            const int l = slot_of[i];
            const XB &x = xb[l];
            const Box &b = buf[l];
            if (!bad[i] && std::isfinite(glo[i]) && std::isfinite(ghi[i]) && glo[i] > 0) { leafx(X_V, x); continue; }
            if (vqok[i]) { leafx(X_VQ, x); continue; }
            if (pol.z) {
                static thread_local l5u::UWork *zw = l5u::new_uwork();
                int nc = 0;
                t0 = T ? now() : 0;
                const bool zc = l5u::uclosed(*zw, b.lo, b.hi, pol.zn, pol.z, &nc, pol.zb);
                if (T) st.secs[7] += now() - t0;
                st.tries[7]++, st.zcalls += nc;
                if (getenv("ZSTAT")) {
                    double wmx = 0;
                    for (int k = 0; k < 10; k++) wmx = std::max(wmx, b.hi[k] - b.lo[k]);
                    std::fprintf(stderr, "ZS %d %d %d %.4g %.4g %.4g %.4g %d %.4g %.4g\n", (int)zc, nc, x.depth, out[l].P_lo, out[l].P_hi, out[l].qR_lo, out[l].qR_hi, (int)bad[i], glo[i], wmx);
                }
                if (zc) { leafx(X_Z, x); continue; }
                if (pol.diag && st.cnt[X_SPLIT] % pol.diag == 0) {
                    std::fprintf(stderr, "Zfail d=%d qR=[%.3g,%.3g] P=[%.3g,%.3g] g=[%.3g,%.3g] bad=%d w=", x.depth, out[l].qR_lo, out[l].qR_hi, out[l].P_lo, out[l].P_hi, glo[i], ghi[i], (int)bad[i]);
                    for (int k = 0; k < 10; k++) std::fprintf(stderr, "%d", SH - 31 + __builtin_clz((unsigned)(x.hi[k] - x.lo[k])));
                    std::fprintf(stderr, "\n");
                    std::fprintf(stderr, " box");
                    for (int k = 0; k < 10; k++) std::fprintf(stderr, " %.10g", b.lo[k]);
                    for (int k = 0; k < 10; k++) std::fprintf(stderr, " %.10g", b.hi[k]);
                    std::fprintf(stderr, "\n");
                    setenv("UDBG", getenv("UDBGX") ? "2" : "1", 1);
                    l5u::uclosed(*zw, b.lo, b.hi, pol.zn, 1, &nc, 0);
                    unsetenv("UDBG");
                }
            }
            const bool near0 = bad[i] || (glo[i] + ghi[i] < 0.04);
            int kind = -1;
            if (pol.u01 && near0 && b.hi[0] > 6.5) {
                t0 = T ? now() : 0;
                l5n::Enc e = l5n::fu(b.lo, b.hi);
                if (T) st.secs[2] += now() - t0;
                st.tries[2]++;
                if (!e.bad && std::isfinite(e.lo) && e.hi < 0) kind = X_U01;
            }
            if (kind < 0 && near0 && b.hi[0] > 7.5) {
                t0 = T ? now() : 0;
                l5n::Enc f = l5n::flat_phi(b.lo, b.hi);
                if (T) st.secs[3] += now() - t0;
                st.tries[3]++;
                if (!f.bad && std::isfinite(f.lo) && f.hi < 0) kind = X_F01;
            }
            if (kind < 0 && l5n::r2_lower(b.lo) > TH_TRIGGER) {
                t0 = T ? now() : 0;
                double g = NAN;
                bool c = l5n::th_closed(b.lo, b.hi, &g);
                if (T) st.secs[4] += now() - t0;
                st.tries[4]++;
                if (c) kind = X_TH;
            }
            if (kind < 0 && pol.grad) {
                double wmax = 0;
                for (int k = 0; k < 10; k++) wmax = std::max(wmax, b.hi[k] - b.lo[k]);
                if (wmax <= GRAD_WIDTH) {
                    double nh[10];
                    t0 = T ? now() : 0;
                    int g = l5n::grad_block(b.lo, b.hi, nh);
                    if (T) st.secs[5] += now() - t0;
                    st.tries[5]++;
                    if (g == 1) kind = X_U;
                    else if (g == 2) kind = X_W;
                    else if (g != 0) throw 2;       // a collapse needs face handling: not supported here
                }
            }
            if (kind >= 0) { leafx(kind, x); continue; }
            if (x.depth >= 400) throw 2;
            if (pol.diag && st.cnt[X_SPLIT] % pol.diag == 0) {
                double a0, a[10], ah, sl = 0;
                l5::x_lin_gam(w, i, &a0, a, &ah);
                for (int k = 0; k < 10; k++) sl += std::fabs(a[k]);
                double rem;
                double sg2[10];
                l5::x_smear_gam(w, i, sg2, nullptr, &rem);
                std::printf("D d=%d bad=%d g=[%.3g,%.3g] c0=%.3g lin=%.3g high=%.3g rem=%.3g qR=[%.3g,%.3g] P=[%.3g,%.3g] r2=%.3f w=", x.depth, (int)bad[i],
                            glo[i], ghi[i], a0, sl, ah - rem, rem, out[l].qR_lo, out[l].qR_hi, out[l].P_lo, out[l].P_hi, l5n::r2_lower(b.lo));
                for (int k = 0; k < 10; k++) std::printf("%d", SH - 31 + __builtin_clz((unsigned)(x.hi[k] - x.lo[k])));
                std::printf(" lo=");
                for (int k = 0; k < 10; k++) std::printf("%.3f ", b.lo[k]);
                std::printf("\n");
            }
            const double *s = nullptr;
            if (pol.ax == 1) s = bad[i] ? sq[l] : sg[i];
            else if (pol.ax == 2) s = (bad[i] || out[l].qR_lo < 0) ? sq[l] : sg[i];
            else if (pol.ax == 3) s = sq[l];
            else if (pol.ax == 4) s = bad[i] ? sP[l] : sg[i];
            else if (pol.ax == 6 || pol.ax == 7) {
                // benefit model: halving axis k removes half of its linear and higher terms of gam, and scales the
                // remainder like rho^5 with rho = (sum of the P smear) / P centre
                double BP = 0, grem, tmp[10], sc[10];
                l5::x_smear_gam(w, i, tmp, nullptr, &grem);
                for (int k = 0; k < 10; k++) BP += sP[l][k];
                if (bad[i] || !std::isfinite(grem)) s = pol.ax == 6 ? sP[l] : sq[l];
                else {
                    for (int k = 0; k < 10; k++) {
                        double f = 1 - sP[l][k] / (2 * BP);
                        sc[k] = 0.5 * sg[i][k] + grem * (1 - f * f * f * f * f);
                    }
                    std::memcpy(svq[i], sc, sizeof sc);
                    s = svq[i];
                }
            }
            else if (pol.ax == 8 || pol.ax == 9) {
                // pencil rule: keep the edge with the largest dP/dD_k long (the slab test subdivides along it), and
                // split the others: first until that edge carries the share pol.share/100 of the variation of P.
                int jp = 0;
                double bestd = -1, tot = 0;
                for (int k = 0; k < 10; k++) {
                    const double d = sP[l][k] / (double)(x.hi[k] - x.lo[k]);
                    if (d > bestd) bestd = d, jp = k;
                    tot += sP[l][k];
                }
                const bool pencil = sP[l][jp] * 100 >= pol.share * tot;
                for (int k = 0; k < 10; k++)
                    svq[i][k] = k == jp ? -1.0 : (!pencil || bad[i] || pol.ax == 9) ? sP[l][k] : sg[i][k];
                s = svq[i];
            }
            else if (pol.ax == 5) s = vqs[i] ? svq[i] : (bad[i] || out[l].qR_lo < 0) ? sq[l] : sg[i];
            split(x, pick_axis(x, s, pol.asp));
        }
    }
    st.left = (int64_t)stack.size();
}
}  // namespace

#include "xrun.hpp"

int main(int argc, char **argv) {
    try {
        if (argc < 2) return 2;
        std::string cmd = argv[1];
        if (setenv("LAM_P", "3", 1) != 0 || !getenv("LAM_P") ||
            std::strcmp(getenv("LAM_P"),"3") != 0 || fegetround()!=FE_TONEAREST) return 3;
        if (!fp_env_ok() || l5n_stub_mask() != 0) return 3;
        if (cmd == "run" || cmd == "check") {
            // xcover run|check TASKFILE OUTDIR THREADS key=value ...   keys: u01 z zr zf zk zw sm zs asp (check ignores them)
            if (argc != 5 || std::strcmp(argv[4],"1") != 0) return 2;
            RunCfg cfg;
            cfg.threads = std::atoi(argv[4]);
            if (cfg.threads < 1 || cfg.threads > 6) return 2;
            cfg.pol.u01 = 0, cfg.pol.z = 4, cfg.pol.zr = 100, cfg.pol.zf = 1, cfg.pol.zk = 0, cfg.pol.zw = 1, cfg.pol.asp = 2, cfg.pol.sm = 0, cfg.pol.zs = 0, cfg.pol.zp = 0, cfg.pol.zm = 50, cfg.pol.zg = 50, cfg.pol.zc = 2, cfg.pol.zd = 2, cfg.pol.g = 1;
            for (int i = 5; i < argc; i++) {
                std::string a = argv[i];
                auto eq = a.find('=');
                if (eq == std::string::npos) return 2;
                std::string k = a.substr(0, eq);
                int v = std::atoi(a.c_str() + eq + 1);
                if (k == "u01") cfg.pol.u01 = v; else if (k == "z") cfg.pol.z = v; else if (k == "zr") cfg.pol.zr = v;
                else if (k == "zf") cfg.pol.zf = v; else if (k == "zk") cfg.pol.zk = v; else if (k == "zw") cfg.pol.zw = v; else if (k == "asp") cfg.pol.asp = v; else if (k == "sm") cfg.pol.sm = v; else if (k == "zs") cfg.pol.zs = v; else if (k == "zp") cfg.pol.zp = v; else if (k == "zm") cfg.pol.zm = v; else if (k == "zg") cfg.pol.zg = v; else if (k == "zc") cfg.pol.zc = v; else if (k == "g") cfg.pol.g = v; else if (k == "zd") cfg.pol.zd = v; else return 2;
            }
            return cmd == "run" ? cmd_run(argv[2], argv[3], cfg) : cmd_check(argv[2], argv[3], cfg);
        }
        if (cmd == "box") {   // xcover box lo0..lo9 hi0..hi9 : one evaluation (diagnostics)
            if (argc < 22) return 2;
            double lo[4][10], hi[4][10];
            for (int k = 0; k < 10; k++) lo[0][k] = std::atof(argv[2 + k]), hi[0][k] = std::atof(argv[12 + k]);
            l5::Work *w = l5::new_work();
            l5::Out o[4];
            l5::eval(*w, 1, lo, hi, l5::OPT_ALL_PHASE2, o);
            std::printf("gam [%.6g, %.6g] bad %d P [%.4g, %.4g] qR [%.4g, %.4g]\n", o[0].gam_lo, o[0].gam_hi, (int)o[0].bad, o[0].P_lo, o[0].P_hi, o[0].qR_lo, o[0].qR_hi);
            return 0;
        }
        if (cmd == "zbox") {
            if (argc < 22) return 2;
            double lo[10], hi[10];
            for (int k = 0; k < 10; k++) lo[k] = std::atof(argv[2 + k]), hi[k] = std::atof(argv[12 + k]);
            int nc = 0;
            bool c = l5u::uclosed(*l5u::new_uwork(), lo, hi, 4, argc > 22 ? std::atoi(argv[22]) : 4, &nc, 3);
            std::printf("zclosed %d calls %d\n", (int)c, nc);
            return 0;
        }
        if (cmd == "pslab") {
            // xcover pslab NSLAB < boxes : one box per line (lo0..lo9 hi0..hi9). For each box: a line
            // "box j s xm h Plo Phi" (or "box fail"), then NSLAB lines "slab ul uh ok r_lo r_hi gam_lo gam_hi" for
            // equal-ratio slabs of [max(Plo,0), Phi]. Numbers are printed with %.17g (exact round trip).
            const int ns = argc > 2 ? std::atoi(argv[2]) : 4;
            if (ns < 1 || ns > 32) return 2;
            l5u::UWork *w = l5u::new_uwork();
            double lo[10], hi[10];
            for (;;) {
                int got = 0;
                for (int k = 0; k < 10; k++) got += std::scanf("%lf", &lo[k]);
                for (int k = 0; k < 10; k++) got += std::scanf("%lf", &hi[k]);
                if (got != 20) break;
                double e[33], out[4][5], info[6], ul[4] = {1, 1, 1, 1}, uh[4] = {2, 2, 2, 2};
                if (!l5u::utest(*w, lo, hi, 1, ul, uh, out, info) || !(info[5] > 0)) { std::printf("box fail\n"); continue; }
                std::printf("box %d %d %.17g %.17g %.17g %.17g\n", (int)info[0], (int)info[1], info[2], info[3], info[4], info[5]);
                const double u0 = info[4] > 0 ? info[4] : 0.0, u1 = info[5];
                e[0] = u0, e[ns] = u1;
                for (int i = 1; i < ns; i++) e[i] = u0 > 0 ? u0 * std::pow(u1 / u0, (double)i / ns) : u1 * ((double)i / ns) * ((double)i / ns);
                for (int i = 0; i < ns; i += 4) {
                    int n = std::min(4, ns - i);
                    for (int q = 0; q < n; q++) ul[q] = e[i + q], uh[q] = e[i + q + 1];
                    l5u::utest(*w, lo, hi, n, ul, uh, out, info);
                    for (int q = 0; q < n; q++)
                        std::printf("slab %.17g %.17g %d %.17g %.17g %.17g %.17g\n", ul[q], uh[q], (int)out[q][0], out[q][1], out[q][2], out[q][3], out[q][4]);
                }
            }
            return 0;
        }
        if (cmd == "explore") {
            // xcover explore r0 .. r9 PREFIX CAP key=value ...   (PREFIX: production cyclic address, '-' for none)
            if (argc < 14) return 2;
            XB x;
            for (int k = 0; k < 10; k++) x.lo[k] = std::atoi(argv[2 + k]) << SH, x.hi[k] = x.lo[k] + (1 << SH);
            x.depth = 0;
            std::string pre = argv[12];
            if (pre == "-") pre = "";
            for (char c : pre) {
                int k = x.depth % 10;
                int32_t mid = x.lo[k] + (x.hi[k] - x.lo[k]) / 2;
                if (c == '0') x.hi[k] = mid; else x.lo[k] = mid;
                x.depth++;
            }
            int64_t cap = std::atoll(argv[13]);
            Pol pol;
            for (int i = 14; i < argc; i++) {
                std::string a = argv[i];
                auto eq = a.find('=');
                std::string k = a.substr(0, eq);
                int v = std::atoi(a.c_str() + eq + 1);
                if (k == "ax") pol.ax = v; else if (k == "u01") pol.u01 = v; else if (k == "grad") pol.grad = v;
                else if (k == "asp") pol.asp = v; else if (k == "timing") pol.timing = v; else if (k == "vq") pol.vq = v; else if (k == "diag") pol.diag = v; else if (k == "z") pol.z = v; else if (k == "zn") pol.zn = v; else if (k == "zb") pol.zb = v; else if (k == "share") pol.share = v; else return 2;
            }
            l5::Work *w = l5::new_work();
            std::vector<XB> stack{x};
            XStat st;
            double t0 = now();
            xrun(*w, pol, stack, cap, st);
            double t = now() - t0;
            std::printf("nodes %lld left %lld secs %.3f rate %.0f maxdepth %d meanleafdepth %.2f\n", (long long)st.nodes,
                        (long long)st.left, t, st.nodes / t, st.maxdepth,
                        (double)st.depth_leaf_sum / std::max<int64_t>(1, st.nodes - st.cnt[X_SPLIT]));
            const char *nm[X_NK] = {"sym", "out", "V", "U01", "F01", "TH", "U", "W", "resid", "split", "collapse", "VQ", "Z"};
            for (int k = 0; k < X_NK; k++) std::printf("%s %lld ", nm[k], (long long)st.cnt[k]);
            std::printf("\ntries p1 %lld p2 %lld U01 %lld F01 %lld TH %lld grad %lld\n", (long long)st.tries[0],
                        (long long)st.tries[1], (long long)st.tries[2], (long long)st.tries[3], (long long)st.tries[4],
                        (long long)st.tries[5]);
            std::printf("Z tries %lld calls %lld secs %.3f\n", (long long)st.tries[7], (long long)st.zcalls, st.secs[7]);
            std::printf("VQ tries %lld secs %.3f cpu %.2f\n", (long long)st.tries[6], st.secs[6], (double)clock() / CLOCKS_PER_SEC);
            if (pol.timing)
                std::printf("secs p1 %.3f p2 %.3f U01 %.3f F01 %.3f TH %.3f grad %.3f\n", st.secs[0], st.secs[1], st.secs[2],
                            st.secs[3], st.secs[4], st.secs[5]);
            std::printf("axsplit");
            for (int k = 0; k < 10; k++) std::printf(" %lld", (long long)st.axsplit[k]);
            std::printf("\n");
            return 0;
        }
    } catch (...) {
        std::fprintf(stderr, "native throw\n");
        return 1;
    }
    return 2;
}
