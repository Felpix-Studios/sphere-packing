// Step 3 speed-up: threaded cover (`run`) and certificate replay (`check`). Included by xdrive.hpp.
//
// Tree. A task is a dyadic box: an integer unit root in [4,8]^10 and a production address (bits; each bit halves
// the first widest edge, lower half for '0'). Below the task box a node is split at the midpoint of one edge: the
// first widest edge (the production rule) unless a record names another edge. A node is named by its bits.
//
// Obligation. Each node carries a set R of intervals of u = P = det Gram (ends open or closed, tracked exactly):
// the node must prove gam > 0 at every D in its box with P(D) > 0 and P(D) in R. A task starts with R = [0, inf).
//
// Records "task addr kind ...":
//   0 sym   sym_prune                                   closes the box
//   1 out   tri_prune at the lower corner, or phase 1 out
//   6 G     xgram::gram_empty at the lower corner (exact integers): the box has no point of D5
//   2 V     phase 2: not BAD, finite bounds, gam_lo > 0
//   3 U01   near0 and hi[0] > 6.5 and fu accepts        (near0 = BAD or gam_lo + gam_hi < 0.04)
//   4 F01   near0 and hi[0] > 7.5 and flat_phi accepts
//   5 TH    r2_lower(lo) > 1.9 and th_closed
//   X ax    plain split along edge ax
//   S j ax  slab calls of leaf PS (c5u.cpp, edge j): the proved slabs are removed from R, the node is then split
//           along edge ax and both children inherit the rest
//   P j ..  as S, and the rest of R misses [max(P_lo, 0), P_hi], the phase 1 range of P on the box: closes the box
// Kinds 0 to 5 are the production predicates, unchanged. A node without a record is a plain split.
// The search may try the tests in any order and skip any of them: a skipped test only costs splits.
// `check` reads the records alone. It walks each task tree in integers and interval end points, so that every
// branch ends in a closing record, and reruns exactly the recorded predicates and slab calls.
#include "../exception_control.hpp"
#include "xgram.hpp"
#include <mutex>
#include <condition_variable>
#include <deque>
#include <fstream>
#include <sstream>
#include <map>
namespace {
typedef std::pair<double, double> Iv;
// An interval of u. ao / bo: the end point a / b is excluded. wait: search hint only.
struct Ob {
    double a, b;
    bool ao, bo;
    int wait;
};
typedef std::vector<Ob> ObSet;
struct Task {
    int32_t root[10];
    std::string prefix;
};
struct Item {
    XB x;
    int task;
    std::string addr;                                // address below the task box
    ObSet R;                                         // obligation: values of u = P still to prove
    int mode = 0;                                    // search: 1 = the new leaf worked at the parent, skip the probe
    int cool = 0, back = 0;                          // search: levels to skip the new leaf, current back-off
};
struct RunCfg {
    Pol pol;
    int threads = 1;
};
inline int first_widest(const XB &x) {
    int ax = 0;
    int32_t wmax = 0;
    for (int k = 0; k < 10; k++) {
        const int32_t w = x.hi[k] - x.lo[k];
        if (w > wmax) wmax = w, ax = k;
    }
    return ax;
}
// The box of a task address, by integer bisection. Returns false on a malformed address.
bool box_of(const Task &t, const std::string &addr, XB &x) {
    for (int k = 0; k < 10; k++) {
        if (t.root[k] < 4 || t.root[k] > 7) return false;
        x.lo[k] = t.root[k] << SH, x.hi[k] = x.lo[k] + (1 << SH);
    }
    x.depth = 0;
    for (int pass = 0; pass < 2; pass++)
        for (char c : pass == 0 ? t.prefix : addr) {
            if (c != '0' && c != '1') return false;
            const int ax = first_widest(x);
            const int32_t w = x.hi[ax] - x.lo[ax];
            if (w < 2 || (w & 1)) return false;
            const int32_t mid = x.lo[ax] + w / 2;
            if (c == '0') x.hi[ax] = mid; else x.lo[ax] = mid;
            x.depth++;
        }
    return true;
}
bool read_tasks(const char *path, std::vector<Task> &tasks) {
    std::ifstream f(path);
    if (!f) return false;
    std::string line;
    while (std::getline(f, line)) {
        if (line.empty() || f.eof()) return false;
        std::istringstream is(line);
        Task t;
        for (int k = 0; k < 10; k++)
            if (!(is >> t.root[k])) return false;
        if (!(is >> t.prefix)) return false;
        std::string canonical;
        for (int k = 0; k < 10; ++k) canonical += std::to_string(t.root[k]) + " ";
        if (line != canonical + t.prefix || t.prefix.size() > 90) return false;
        if (t.prefix == "-") t.prefix.clear();
        XB x;
        if (!box_of(t, "", x)) return false;
        tasks.push_back(t);
    }
    return f.eof() && !f.bad() && !tasks.empty() && tasks.size() <= 41959;
}

// ---- predicates (shared by search and check) ----
struct Eval {
    l5::Work *w = l5::new_work();
    l5u::UWork *u = l5u::new_uwork();
};
struct Val {
    bool out = false, bad = true, V = false, near0 = true;
    double glo = NAN, ghi = NAN;
    double P_lo = NAN, P_hi = NAN;     // phase 1 engine bounds of P = det Gram on the box
    int j = 0;                         // search data: edge with the largest smear of P
};
// phase 1 and, where not out, phase 2 on n <= 4 boxes (lanes are independent)
void values_of(Eval &e, int n, const Box *b, Val *v) {
    double lo[4][10], hi[4][10];
    for (int l = 0; l < n; l++)
        for (int k = 0; k < 10; k++) lo[l][k] = b[l].lo[k], hi[l][k] = b[l].hi[k];
    l5::Out o[4];
    l5::phase1(*e.w, n, lo, hi, 0, o);
    if (l5::stage_size(*e.w) != 0) throw 2;
    int slot[4], m = 0;
    for (int l = 0; l < n; l++) {
        v[l] = Val();
        v[l].P_lo = o[l].P_lo, v[l].P_hi = o[l].P_hi;
        if (o[l].out) { v[l].out = true; continue; }
        double s[10];
        l5::x_smear_P(*e.w, l, s, nullptr, nullptr);
        for (int k = 1; k < 10; k++)
            if (s[k] > s[v[l].j]) v[l].j = k;
        l5::stage_add(*e.w, l, lo[l], hi[l]);
        slot[m++] = l;
    }
    if (m == 0) return;
    double glo[4], ghi[4];
    bool bad[4];
    l5::phase2(*e.w, 0, glo, ghi, bad);
    for (int q = 0; q < m; q++) {
        Val &x = v[slot[q]];
        x.bad = bad[q], x.glo = glo[q], x.ghi = ghi[q];
        x.V = !bad[q] && std::isfinite(glo[q]) && std::isfinite(ghi[q]) && glo[q] > 0;
        x.near0 = bad[q] || (glo[q] + ghi[q] < 0.04);
    }
}
Val value_of(Eval &e, const Box &b) {
    Val v;
    values_of(e, 1, &b, &v);
    return v;
}
bool pred_u01(const Box &b, bool near0) {
    if (!(near0 && b.hi[0] > 6.5)) return false;
    l5n::Enc e = l5n::fu(b.lo, b.hi);
    return !e.bad && std::isfinite(e.lo) && e.hi < 0;
}
bool pred_f01(const Box &b, bool near0) {
    if (!(near0 && b.hi[0] > 7.5)) return false;
    l5n::Enc f = l5n::flat_phi(b.lo, b.hi);
    return !f.bad && std::isfinite(f.lo) && f.hi < 0;
}
bool pred_th(const Box &b) {
    if (!(l5n::r2_lower(b.lo) > TH_TRIGGER)) return false;
    double g = NAN;
    return l5n::th_closed(b.lo, b.hi, &g);
}

// ---- obligations: sets of intervals of u, with exact open and closed ends ----
inline bool ob_empty(const Ob &r) { return !(r.a <= r.b) || (r.a == r.b && (r.ao || r.bo)); }
// r minus the closed interval [sa, sb], exactly
inline void ob_minus1(const Ob &r, double sa, double sb, ObSet &out) {
    if (sb < r.a || sa > r.b) { out.push_back(r); return; }
    if (r.a < sa) { Ob q = r; q.b = sa, q.bo = true; out.push_back(q); }
    if (r.b > sb) { Ob q = r; q.a = sb, q.ao = true; out.push_back(q); }
}
// r intersected with the closed interval [lo, hi], exactly (may be empty)
inline Ob ob_clip(const Ob &r, double lo, double hi) {
    Ob q = r;
    if (q.a < lo) q.a = lo, q.ao = false;
    if (q.b > hi) q.b = hi, q.bo = false;
    return q;
}
// One recorded uslabs call: n slabs, bit l of mask set if slab l was proved.
struct Call {
    int n = 0, mask = 0;
    double a[4], b[4];
};
// Reruns a call on the box of the last successful ubox_j. True iff every slab named by the mask is proved again.
bool call_ok(Eval &e, const Call &c) {
    if (c.n < 1 || c.n > 4 || c.mask < 1 || c.mask >= (1 << c.n)) return false;
    double glo[4], ghi[4];
    bool ok[4];
    l5u::uslabs(*e.u, c.n, c.a, c.b, glo, ghi, ok, nullptr, nullptr);
    for (int l = 0; l < c.n; l++)
        if (((c.mask >> l) & 1) && !(ok[l] && glo[l] > 0)) return false;
    return true;
}
// R minus all slabs proved by the calls
ObSet ob_minus(const ObSet &R, const std::vector<Call> &calls) {
    ObSet cur = R, nx;
    for (const Call &c : calls)
        for (int l = 0; l < c.n; l++)
            if ((c.mask >> l) & 1) {
                nx.clear();
                for (const Ob &r : cur) ob_minus1(r, c.a[l], c.b[l], nx);
                cur.swap(nx);
            }
    return cur;
}
// True iff no point of R lies in [max(P_lo, 0), P_hi]
bool ob_closed(const ObSet &R, double P_lo, double P_hi) {
    if (!(std::isfinite(P_lo) && std::isfinite(P_hi))) return false;
    const double L0 = P_lo > 0 ? P_lo : 0.0;
    for (const Ob &r : R)
        if (!ob_empty(ob_clip(r, L0, P_hi))) return false;
    return true;
}

// Search side of leaf PS at one node. Fills the calls that proved something and the obligation Rout for the
// children. Everything here is search: the checker reruns only the recorded calls and recomputes Rout by ob_minus.
struct PsStat {
    int64_t tries = 0, calls = 0, slabs = 0, proved = 0, waits = 0;
};
void ps_node(Eval &e, const Box &b, const Val &v, const Pol &pol, const ObSet &R, std::vector<Call> &calls, ObSet &Rout, bool &closed, PsStat &st, double score[10]) {
    calls.clear(), Rout.clear(), closed = false;
    for (int k = 0; k < 10; k++) score[k] = 0;
    if (ob_closed(R, v.P_lo, v.P_hi)) { Rout = R; closed = true; return; }
    const double L0 = v.P_lo > 0 ? v.P_lo : 0.0, H0 = v.P_hi;
    const double rho = 1.0 + pol.zr / 1000.0;
    const int budget = 4 * pol.z;
    struct Plan {
        int piece;
        double a, b;
        int state, wait;       // state 0 untested, 1 proved, 2 failed
    };
    std::vector<Plan> sl;
    std::vector<char> attack(R.size(), 0), rel(R.size(), 0);
    std::vector<Iv> pc;
    std::vector<int> pci;
    double lam = 0;
    bool ready = std::isfinite(H0);
    for (size_t i = 0; i < R.size() && ready; i++) {
        const Ob c = ob_clip(R[i], L0, H0);
        if (ob_empty(c)) continue;
        rel[i] = 1;
        if (R[i].wait > 0) { st.waits++; continue; }
        double a = c.a, d = c.b;
        if (!(d > 0)) continue;
        if (a == d) a = d * (1 - 0x1p-10);
        else if (!(a > 0) || a < d * std::pow(rho, -2.0 * budget)) a = std::max(a, d * std::pow(rho, -8.0));
        if (!(a > 0 && a < d)) continue;
        attack[i] = 1;
        pc.push_back({a, d}), pci.push_back((int)i);
        lam += std::log(d / a);
    }
    auto pass_down = [&]() {
        Rout = R;
        for (size_t i = 0; i < R.size(); i++)
            if (rel[i] && Rout[i].wait > 0) Rout[i].wait--;
    };
    if (pc.empty() || !l5u::ubox_j(*e.u, b.lo, b.hi, v.j)) { pass_down(); return; }
    st.tries++;
    const double lr = std::max(std::log(rho), lam / budget);
    for (size_t p = 0; p < pc.size(); p++) {
        const Iv t = pc[p];
        const int n = std::max(1, (int)std::ceil(std::log(t.second / t.first) / lr - 1e-9));
        std::vector<double> ed(n + 1);
        ed[0] = t.first, ed[n] = t.second;
        bool good = true;
        for (int i = 1; i < n; i++) ed[i] = t.first * std::pow(t.second / t.first, (double)i / n);
        for (int i = 0; i < n; i++) good = good && ed[i] < ed[i + 1];
        if (!good) { sl.push_back({pci[p], t.first, t.second, 0, 0}); continue; }
        for (int i = 0; i < n; i++) sl.push_back({pci[p], ed[i], ed[i + 1], 0, 0});
    }
    // call order: the first call takes four slabs spread over the list. If it proves nothing, give up here.
    const int N = (int)sl.size();
    std::vector<int> order;
    std::vector<char> used(N, 0);
    for (int k = 0; k < 4 && k < N; k++) {
        const int i = N <= 4 ? k : (int)std::lround((double)k * (N - 1) / 3.0);
        if (!used[i]) used[i] = 1, order.push_back(i);
    }
    for (int i = 0; i < N; i++)
        if (!used[i]) order.push_back(i);
    int ncall = 0;
    std::vector<int> again;       // failed slabs worth halving here
    auto run_group = [&](std::vector<int> g, bool may_halve) -> int {
        // lane filling: halve the widest slab (geometric midpoint) until four lanes are used
        while (pol.zf && g.size() < 4) {
            int w = g[0];
            for (int q : g)
                if (sl[q].b / sl[q].a > sl[w].b / sl[w].a) w = q;
            const double mid = std::sqrt(sl[w].a * sl[w].b);
            if (!(mid > sl[w].a && mid < sl[w].b)) break;
            sl.push_back({sl[w].piece, mid, sl[w].b, 0, 0});
            sl[w].b = mid;
            g.push_back((int)sl.size() - 1);
        }
        Call c{};
        c.n = (int)g.size();
        for (int l = 0; l < c.n; l++) c.a[l] = sl[g[l]].a, c.b[l] = sl[g[l]].b;
        double glo[4], ghi[4], pl[4], sm[4][11];
        bool ok[4];
        l5u::uslabs(*e.u, c.n, c.a, c.b, glo, ghi, ok, pl, sm);
        st.calls++, st.slabs += c.n, ncall++;
        int np = 0;
        for (int l = 0; l < c.n; l++) {
            Plan &q = sl[g[l]];
            if (ok[l] && glo[l] > 0) { c.mask |= 1 << l, np++, q.state = 1; continue; }
            q.state = 2;
            if (!std::isfinite(glo[l])) continue;
            // what would help this slab: halving edge k gains about sm[k] / 2, halving edge j about sm[10] / 2,
            // halving the slab about sm[j] / 2
            double best = sm[l][10];
            for (int k = 0; k < 10; k++)
                if (k != v.j) best = std::max(best, sm[l][k]);
            if (may_halve && pol.zs && sm[l][v.j] > best) { q.state = 3, again.push_back(g[l]); continue; }
            for (int k = 0; k < 10; k++) score[k] += k == v.j ? sm[l][10] : sm[l][k];
        }
        st.proved += np;
        if (np) calls.push_back(c);
        return np;
    };
    for (size_t i = 0; i < order.size() && ncall < pol.z; i += 4) {
        const int np = run_group(std::vector<int>(order.begin() + i, order.begin() + std::min(order.size(), i + 4)), true);
        if (i == 0 && np == 0) break;
    }
    // halve the slabs marked above and test the halves once
    {
        std::vector<int> halves;
        for (int q : again) {
            const double mid = std::sqrt(sl[q].a * sl[q].b);
            if (!(mid > sl[q].a && mid < sl[q].b)) { sl[q].state = 2; continue; }
            sl.push_back({sl[q].piece, mid, sl[q].b, 0, 0});
            sl[q].b = mid, sl[q].state = 0;
            halves.push_back(q), halves.push_back((int)sl.size() - 1);
        }
        for (size_t i = 0; i < halves.size() && ncall < pol.z + 2; i += 4)
            run_group(std::vector<int>(halves.begin() + i, halves.begin() + std::min(halves.size(), i + 4)), false);
    }
    for (Plan &q : sl)
        if (q.state == 3) q.state = 2;
    // new obligation: each attacked piece minus its proved slabs, cut at the ends of failed slabs so that every
    // part carries the wait of the failed slab it lies in
    for (size_t i = 0; i < R.size(); i++) {
        if (!attack[i]) {
            Ob r = R[i];
            if (rel[i] && r.wait > 0) r.wait--;
            Rout.push_back(r);
            continue;
        }
        ObSet cur = {R[i]}, nx;
        for (const Plan &q : sl)
            if (q.piece == (int)i && q.state == 1) {
                nx.clear();
                for (const Ob &r : cur) ob_minus1(r, q.a, q.b, nx);
                cur.swap(nx);
            }
        for (const Plan &q : sl)
            if (q.piece == (int)i && q.state == 2) {
                nx.clear();
                for (const Ob &r : cur) {
                    Ob rest = r;
                    for (const double x : {q.a, q.b})
                        if (x > rest.a && x < rest.b) {
                            Ob left = rest;
                            left.b = x, left.bo = false;
                            nx.push_back(left);
                            rest.a = x, rest.ao = true;
                        }
                    nx.push_back(rest);
                }
                cur.swap(nx);
            }
        for (Ob &r : cur) {
            r.wait = 0;
            const double mid = 0.5 * (r.a + r.b);
            for (const Plan &q : sl)
                if (q.piece == (int)i && q.state == 2 && q.a <= mid && mid <= q.b) r.wait = q.wait;
            Rout.push_back(r);
        }
    }
    closed = ob_closed(Rout, v.P_lo, v.P_hi);
}

// ---- search ----
struct Shared {
    std::mutex m;
    std::condition_variable cv;
    std::deque<Item> q;
    int idle = 0, nthreads = 0;
    bool done = false, failed = false;
    std::atomic<int> want{0};          // some worker is idle: donate
};
struct WorkerOut {
    std::string recs;
    int64_t cnt[128] = {};             // by record letter; 's' = splits
    int64_t nodes = 0, probe_ok = 0, probe_fail = 0, probe_waste = 0;
    PsStat ps;
};
void put_rec(std::string &o, const Item &it, char kind, int j, const std::vector<Call> *calls, int ax = -1) {
    char buf[64];
    o += std::to_string(it.task);
    o += ' ';
    o += it.addr.empty() ? "-" : it.addr;
    o += ' ';
    o += kind;
    if (kind == 'X') {
        std::snprintf(buf, sizeof buf, " %d", ax);
        o += buf;
    }
    if (calls) {
        if (kind == 'S') std::snprintf(buf, sizeof buf, " %d %d %zu", j, ax, calls->size());
        else std::snprintf(buf, sizeof buf, " %d %zu", j, calls->size());
        o += buf;
        for (const Call &c : *calls) {
            std::snprintf(buf, sizeof buf, " %d %d", c.n, c.mask);
            o += buf;
            for (int l = 0; l < c.n; l++) {
                std::snprintf(buf, sizeof buf, " %a %a", c.a[l], c.b[l]);
                o += buf;
            }
        }
    }
    o += '\n';
}
// Probe (search): the production tests alone, below a node that they did not close, with first-widest splits and at
// most cap nodes. True iff the subtree closes; its records are then appended. Otherwise nothing is kept.
bool probe(Eval &e, const Item &root, const Pol &pol, int cap, WorkerOut &o) {
    std::string out;
    int64_t c[128] = {}, n = 0;
    std::vector<Item> st;
    auto split = [&](const Item &it) {
        const int ax = first_widest(it.x);
        const int32_t w = it.x.hi[ax] - it.x.lo[ax];
        if (w < 2 || (w & 1) || it.x.depth >= 200) return false;
        Item a = it, b = it;
        const int32_t mid = it.x.lo[ax] + w / 2;
        a.x.hi[ax] = mid, b.x.lo[ax] = mid;
        a.x.depth = b.x.depth = it.x.depth + 1;
        a.addr += '0', b.addr += '1';
        st.push_back(std::move(b)), st.push_back(std::move(a));
        c['s']++;
        return true;
    };
    if (!split(root)) return false;
    while (!st.empty()) {
        Item its[4];
        Box bs[4];
        Val vs[4];
        int m = 0;
        while (m < 4 && !st.empty()) {
            if (++n > cap) { o.probe_waste += n - 1; return false; }
            Item it = std::move(st.back());
            st.pop_back();
            Box b;
            tobox(it.x, b);
            const char k0 = sym_prune(b) ? '0' : tri_prune(b.lo) ? '1' : pol.g && xgram::gram_empty(it.x.lo, SH) ? '6' : 0;
            if (k0) { c[(int)k0]++, put_rec(out, it, k0, 0, nullptr); continue; }
            its[m] = std::move(it), bs[m] = b, m++;
        }
        if (m == 0) continue;
        values_of(e, m, bs, vs);
        for (int q = m - 1; q >= 0; q--) {
            const Val &v = vs[q];
            char kind = 0;
            if (v.out) kind = '1';
            else if (v.V) kind = '2';
            else {
                if (pol.u01 && pred_u01(bs[q], v.near0)) kind = '3';
                if (!kind && pred_f01(bs[q], v.near0)) kind = '4';
                if (!kind && pred_th(bs[q])) kind = '5';
            }
            if (kind) { c[(int)kind]++, put_rec(out, its[q], kind, 0, nullptr); continue; }
            if (!split(its[q])) { o.probe_waste += n; return false; }
        }
    }
    o.recs += out;
    for (int k = 0; k < 128; k++) o.cnt[k] += c[k];
    o.nodes += n;
    return true;
}
void search_worker(Shared &S, const RunCfg &cfg, WorkerOut &o) {
    Eval e;
    std::vector<Item> stack;
    const Pol &pol = cfg.pol;
    std::vector<Call> calls;
    try {
        if (!fp_env_ok()) throw 6;
        for (;;) {
            if (stack.empty()) {
                std::unique_lock<std::mutex> lk(S.m);
                S.idle++;
                S.want = S.idle;
                while (S.q.empty() && !S.done) {
                    if (S.idle == S.nthreads) { S.done = true; S.cv.notify_all(); break; }
                    S.cv.wait(lk);
                }
                if (S.q.empty()) return;
                stack.push_back(std::move(S.q.front()));
                S.q.pop_front();
                S.idle--;
                S.want = S.idle;
            }
            if (S.want.load(std::memory_order_relaxed) > 0 && stack.size() >= 2) {
                std::lock_guard<std::mutex> lk(S.m);     // donate the oldest (largest) open box
                S.q.push_back(std::move(stack.front()));
                stack.erase(stack.begin());
                S.cv.notify_one();
            }
            // up to four nodes per engine call (one lane each)
            Item its[4];
            Box bs[4];
            Val vs[4];
            int n = 0;
            while (n < 4 && !stack.empty()) {
                Item it = std::move(stack.back());
                stack.pop_back();
                o.nodes++;
                Box b;
                tobox(it.x, b);
                const char k0 = sym_prune(b) ? '0' : tri_prune(b.lo) ? '1' : pol.g && xgram::gram_empty(it.x.lo, SH) ? '6' : 0;
                if (k0) { o.cnt[(int)k0]++, put_rec(o.recs, it, k0, 0, nullptr); continue; }
                its[n] = std::move(it), bs[n] = b, n++;
            }
            if (n == 0) continue;
            values_of(e, n, bs, vs);
            for (int q = n - 1; q >= 0; q--) {       // reverse: the first popped node's children end on top
                Item &it = its[q];
                const Box &b = bs[q];
                const Val &v = vs[q];
                char kind = 0;
                bool with_calls = false, srec = false, ps_on = false;
                double score[10] = {};
                if (v.out) kind = '1';
                else if (v.V) kind = '2';
                else {
                    if (pol.u01 && pred_u01(b, v.near0)) kind = '3';
                    if (!kind && pred_f01(b, v.near0)) kind = '4';
                    if (!kind && pred_th(b)) kind = '5';
                    if (!kind && pol.z && pol.zp > 0 && it.mode == 0) {
                        // the cheap way first: if the production tests close this subtree within zp nodes, keep that
                        if (probe(e, it, pol, pol.zp, o)) { o.probe_ok++; continue; }
                        o.probe_fail++;
                    }
                    // gate (search): the new leaf costs about 15 production nodes. Try it only where the production
                    // bound misses badly: BAD, or the lower bound is below -zg/10 times the midpoint of the bounds.
                    bool wild = true;
                    if (pol.zg > 0 && !v.bad && std::isfinite(v.glo) && std::isfinite(v.ghi)) {
                        const double mid = 0.5 * (v.glo + v.ghi);
                        wild = !(mid > 0) || v.glo < -0.1 * pol.zg * mid;
                    }
                    // back-off (search): after an attempt that proved nothing, skip the new leaf for 1, 2, 4, ...
                    // levels (at most zc); any proved slab resets it. Boxes wider than 2^-zd never try it.
                    const int ax1 = first_widest(it.x);
                    const bool small = (int64_t)(it.x.hi[ax1] - it.x.lo[ax1]) << pol.zd <= (int64_t)1 << SH;
                    const bool cooling = it.cool > 0;
                    if (cooling) it.cool--;
                    if (!kind && pol.z && wild && small && !cooling) {
                        ObSet Rout;
                        bool closed = false;
                        const int64_t t0 = o.ps.tries, s0 = o.ps.slabs, p0 = o.ps.proved;
                        ps_node(e, b, v, pol, it.R, calls, Rout, closed, o.ps, score);
                        ps_on = o.ps.tries != t0;
                        it.mode = (o.ps.proved - p0) * 100 >= (int64_t)pol.zm * (o.ps.slabs - s0) && o.ps.proved > p0;
                        if (o.ps.proved > p0 || o.ps.slabs == s0) it.back = 0, it.cool = 0;
                        else it.back = std::min(pol.zc, std::max(1, 2 * it.back)), it.cool = it.back;
                        if (closed) kind = 'P', with_calls = true;
                        else if (!calls.empty()) srec = true;
                        it.R.swap(Rout);
                    }
                }
                if (kind) {
                    o.cnt[(int)kind]++;
                    put_rec(o.recs, it, kind, v.j, with_calls ? &calls : nullptr);
                    continue;
                }
                const int ax0 = first_widest(it.x);
                int ax = ax0;
                if (ps_on && pol.sm) {
                    // split the edge that the failed slabs say helps most, among edges at least wmax / 2^asp wide
                    const int32_t wmax = it.x.hi[ax0] - it.x.lo[ax0];
                    double best = 0;
                    for (int k = 0; k < 10; k++)
                        if ((int64_t)(it.x.hi[k] - it.x.lo[k]) << pol.asp >= wmax && score[k] > best) best = score[k], ax = k;
                }
                const int32_t w = it.x.hi[ax] - it.x.lo[ax];
                if (w < 2 || (w & 1) || it.x.depth >= 200) throw 2;      // grid exhausted: fail the run
                if (srec) put_rec(o.recs, it, 'S', v.j, &calls, ax), o.cnt['S']++;
                else if (ax != ax0) put_rec(o.recs, it, 'X', 0, nullptr, ax), o.cnt['X']++;
                o.cnt['s']++;
                Item a = it, c = it;
                const int32_t mid = it.x.lo[ax] + w / 2;
                a.x.hi[ax] = mid, c.x.lo[ax] = mid;
                a.x.depth = c.x.depth = it.x.depth + 1;
                a.addr += '0', c.addr += '1';
                stack.push_back(std::move(c));
                stack.push_back(std::move(a));
            }
        }
    } catch (...) {
        std::lock_guard<std::mutex> lk(S.m);
        S.failed = true, S.done = true;
        S.cv.notify_all();
    }
}

int cmd_run(const char *taskfile, const char *outdir, const RunCfg &cfg) {
    std::vector<Task> tasks;
    if (!read_tasks(taskfile, tasks)) return 2;
    Shared S;
    S.nthreads = cfg.threads;
    for (size_t i = 0; i < tasks.size(); i++) {
        Item it;
        if (!box_of(tasks[i], "", it.x)) return 2;
        it.x.depth = 0;
        it.task = (int)i;
        it.R = {Ob{0.0, INFINITY, false, false, 0}};
        S.q.push_back(it);
    }
    {   // warm-up of lazily initialised leaf libraries in this thread (as l5n_run)
        Box b;
        tobox(S.q.front().x, b);
        double g;
        (void)l5n::fu(b.lo, b.hi), (void)l5n::flat_phi(b.lo, b.hi), (void)l5n::th_closed(b.lo, b.hi, &g);
        tm4::init();
    }
    std::vector<WorkerOut> outs(cfg.threads);
    std::vector<std::thread> th;
    const double t0 = now();
    for (int i = 0; i < cfg.threads; i++) th.emplace_back(search_worker, std::ref(S), std::cref(cfg), std::ref(outs[i]));
    for (auto &t : th) t.join();
    const double secs = now() - t0;
    if (S.failed || !S.q.empty()) { std::fprintf(stderr, "run failed\n"); return 1; }
    std::string od = outdir;
    std::ofstream lf(od + "/records.txt");
    WorkerOut tot;
    for (auto &o : outs) {
        lf << o.recs;
        for (int k = 0; k < 128; k++) tot.cnt[k] += o.cnt[k];
        tot.nodes += o.nodes;
        tot.ps.tries += o.ps.tries, tot.ps.calls += o.ps.calls, tot.ps.slabs += o.ps.slabs, tot.ps.proved += o.ps.proved;
        tot.ps.waits += o.ps.waits;
        tot.probe_ok += o.probe_ok, tot.probe_fail += o.probe_fail, tot.probe_waste += o.probe_waste;
    }
    lf.close();
    if (!lf) return 1;
    std::ofstream sf(od + "/run.json");
    const Pol &p = cfg.pol;
    sf << "{\"tasks\": " << tasks.size() << ", \"threads\": " << cfg.threads << ", \"nodes\": " << tot.nodes << ", \"splits\": "
       << tot.cnt['s'] << ", \"sym\": " << tot.cnt['0'] << ", \"out\": " << tot.cnt['1'] << ", \"V\": " << tot.cnt['2'] << ", \"U01\": "
       << tot.cnt['3'] << ", \"F01\": " << tot.cnt['4'] << ", \"TH\": " << tot.cnt['5'] << ", \"G\": " << tot.cnt['6'] << ", \"g\": " << p.g << ", \"PS\": " << tot.cnt['P'] << ", \"S\": "
       << tot.cnt['S'] << ", \"ps_tries\": " << tot.ps.tries << ", \"ps_calls\": " << tot.ps.calls << ", \"ps_slabs\": " << tot.ps.slabs
       << ", \"ps_proved\": " << tot.ps.proved << ", \"wall_secs\": " << secs << ", \"cpu_secs\": " << (double)clock() / CLOCKS_PER_SEC
       << ", \"probe_ok\": " << tot.probe_ok << ", \"probe_fail\": " << tot.probe_fail << ", \"probe_waste\": " << tot.probe_waste
       << ", \"zg\": " << p.zg << ", \"zd\": " << p.zd << ", \"zc\": " << p.zc << ", \"zp\": " << p.zp << ", \"zm\": " << p.zm << ", \"X\": " << tot.cnt['X'] << ", \"asp\": " << p.asp << ", \"u01\": " << p.u01 << ", \"z\": " << p.z << ", \"zr\": " << p.zr << ", \"zk\": " << p.zk << ", \"zw\": " << p.zw
       << ", \"zf\": " << p.zf << "}\n";
    sf.close();
    std::printf("RUN COMPLETE tasks %zu nodes %lld (+%lld probe waste, probes %lld ok %lld failed) splits %lld PS %lld S %lld V %lld G %lld TH %lld F01 %lld tries %lld calls %lld slabs %lld proved %lld wall %.3f cpu %.2f\n",
                tasks.size(), (long long)tot.nodes, (long long)tot.probe_waste, (long long)tot.probe_ok, (long long)tot.probe_fail, (long long)tot.cnt['s'], (long long)tot.cnt['P'], (long long)tot.cnt['S'],
                (long long)tot.cnt['2'], (long long)tot.cnt['6'], (long long)tot.cnt['5'], (long long)tot.cnt['4'], (long long)tot.ps.tries,
                (long long)tot.ps.calls, (long long)tot.ps.slabs, (long long)tot.ps.proved, secs, (double)clock() / CLOCKS_PER_SEC);
    return sf ? 0 : 1;
}

// ---- check ----
struct Rec {
    std::string addr;
    char kind = 0;
    int j = 0, ax = -1;
    XB x;                  // the node's box (filled by the walk)
    std::vector<Call> calls;
    ObSet rest;            // P records: obligation left after the node's own slabs (filled by the walk)
    bool seen = false;
};
bool has_prefix(const std::string &a, const std::string &p) { return a.size() >= p.size() && a.compare(0, p.size(), p) == 0; }
// Walk of one task tree. recs sorted by address, addresses distinct. True iff every branch below cur ends in a
// closing record. Marks the records it uses.
bool walk(std::vector<Rec> &recs, std::string &cur, const XB &x, const ObSet &R) {
    if (cur.size() > 220) return false;
    auto it = std::lower_bound(recs.begin(), recs.end(), cur, [](const Rec &r, const std::string &a) { return r.addr < a; });
    if (it == recs.end() || !has_prefix(it->addr, cur)) return false;       // nothing at or below this node
    const ObSet *Rn = &R;
    ObSet R2;
    int ax = first_widest(x);
    if (it->addr == cur) {
        Rec &r = *it;
        r.seen = true;
        r.x = x;
        if (r.kind >= '0' && r.kind <= '6') return true;
        if (r.kind == 'X') ax = r.ax;
        else {
            if (r.kind != 'P' && r.kind != 'S') return false;
            R2 = ob_minus(R, r.calls);
            if (r.kind == 'P') { r.rest = R2; return true; }
            Rn = &R2;
            ax = r.ax;
        }
    }
    if (ax < 0 || ax > 9) return false;
    const int32_t w = x.hi[ax] - x.lo[ax];
    if (w < 2 || (w & 1)) return false;
    XB a = x, c = x;
    a.hi[ax] = x.lo[ax] + w / 2, c.lo[ax] = x.lo[ax] + w / 2;
    cur.push_back('0');
    if (!walk(recs, cur, a, *Rn)) return false;
    cur.back() = '1';
    if (!walk(recs, cur, c, *Rn)) return false;
    cur.pop_back();
    return true;
}
// Does the replay of this record need the phase 1 / phase 2 values of its box?
bool needs_val(const Rec &r, const Box &b) {
    return r.kind == '2' || r.kind == '3' || r.kind == '4' || r.kind == 'P' || (r.kind == '1' && !tri_prune(b.lo));
}
bool box_valid(const Box &b) {
    for (int k = 0; k < 10; k++)
        if (!(b.lo[k] >= 4.0 && b.lo[k] < b.hi[k] && b.hi[k] <= 8.0)) return false;
    return true;
}
// v: the values of the box from values_of, used only where needs_val is true.
bool replay_rec(Eval &e, const Rec &r, const Box &b, const Val &v) {
    if (!box_valid(b)) return false;
    switch (r.kind) {
    case '0': return sym_prune(b);
    case '1': return tri_prune(b.lo) || v.out;
    case '2': return !v.out && v.V;
    case '3': return !v.out && pred_u01(b, v.near0);
    case '4': return !v.out && pred_f01(b, v.near0);
    case '5': return pred_th(b);
    case '6': return xgram::gram_empty(r.x.lo, SH);      // exact integers: the box has no point of D5
    case 'X': return true;      // structure only, checked by the walk
    case 'S':
    case 'P': {
        if (!r.calls.empty()) {
            if (r.j < 0 || r.j > 9 || !l5u::ubox_j(*e.u, b.lo, b.hi, r.j)) return false;
            for (const Call &c : r.calls)
                if (!call_ok(e, c)) return false;
        } else if (r.kind == 'S') return false;
        if (r.kind == 'S') return true;
        return v.P_lo <= v.P_hi && ob_closed(r.rest, v.P_lo, v.P_hi);       // phase 1 bounds of P on the box
    }
    }
    return false;
}
bool parse_rec(const std::string &line, long long &ti, Rec &r) {
    std::istringstream is(line);
    std::string kind, extra;
    if (!(is >> ti >> r.addr >> kind) || kind.size() != 1) return false;
    r.kind = kind[0];
    if (r.addr == "-") r.addr.clear();
    for (char c : r.addr)
        if (c != '0' && c != '1') return false;
    if (r.kind == 'X') {
        if (!(is >> r.ax) || r.ax < 0 || r.ax > 9) return false;
    } else if (r.kind == 'P' || r.kind == 'S') {
        long long nc;
        if (!(is >> r.j) || r.j < 0 || r.j > 9) return false;
        if (r.kind == 'S' && (!(is >> r.ax) || r.ax < 0 || r.ax > 9)) return false;
        if (!(is >> nc) || nc < 0 || nc > 64) return false;
        for (long long i = 0; i < nc; i++) {
            Call c{};
            if (!(is >> c.n >> c.mask) || c.n < 1 || c.n > 4 || c.mask < 1 || c.mask >= (1 << c.n)) return false;
            for (int l = 0; l < c.n; l++) {
                std::string sa, sb;
                if (!(is >> sa >> sb)) return false;
                char *ea = nullptr, *eb = nullptr;
                c.a[l] = std::strtod(sa.c_str(), &ea), c.b[l] = std::strtod(sb.c_str(), &eb);
                if (*ea || *eb || !(c.a[l] >= 0 && c.a[l] < c.b[l] && std::isfinite(c.b[l]))) return false;
            }
            r.calls.push_back(c);
        }
    } else if (!(r.kind >= '0' && r.kind <= '6')) return false;
    return !(is >> extra);
}
int cmd_check(const char *taskfile, const char *outdir, const RunCfg &cfg) {
    std::vector<Task> tasks;
    if (!read_tasks(taskfile, tasks)) return 2;
    std::vector<std::vector<Rec>> recs(tasks.size());
    {
        std::ifstream f(std::string(outdir) + "/records.txt");
        if (!f) return 2;
        std::string line;
        while (std::getline(f, line)) {
            long long ti;
            Rec r{};
            if (!parse_rec(line, ti, r) || ti < 0 || ti >= (long long)tasks.size()) { std::printf("CHECK FAILED malformed record\n"); return 1; }
            if (f.eof() || r.kind == '3' || r.addr.size()+tasks[ti].prefix.size() > 90) return 1;
            // Accept exactly the production generator's record representation.
            // In particular, slab endpoints round-trip as canonical binary64 hex.
            Item item{};
            item.task = (int)ti;
            item.addr = r.addr;
            std::string canon;
            put_rec(canon, item, r.kind, r.j, (r.kind=='P'||r.kind=='S') ? &r.calls : nullptr, r.ax);
            if (canon != line + "\n") return 1;
            recs[ti].push_back(std::move(r));
        }
        if (!f.eof() || f.bad()) return 1;
    }
    int64_t nrec = 0;
    for (size_t i = 0; i < tasks.size(); i++) {
        std::sort(recs[i].begin(), recs[i].end(), [](const Rec &a, const Rec &b) { return a.addr < b.addr; });
        for (size_t j = 1; j < recs[i].size(); j++)
            if (recs[i][j].addr == recs[i][j - 1].addr) { std::printf("CHECK FAILED duplicate record\n"); return 1; }
        std::string cur;
        const ObSet R0 = {Ob{0.0, INFINITY, false, false, 0}};
        XB x0;
        if (!box_of(tasks[i], "", x0) || !walk(recs[i], cur, x0, R0)) { std::printf("CHECK FAILED coverage, task %zu\n", i); return 1; }
        for (const Rec &r : recs[i])
            if (!r.seen) { std::printf("CHECK FAILED record outside the tree, task %zu\n", i); return 1; }
        // All old predicates retain the reviewed 1/512 dyadic grid.
        for (const Rec &r : recs[i]) {
            for (int k=0; k<10; ++k)
                if ((r.x.lo[k] | r.x.hi[k]) & ((1 << (SH-9))-1)) return 1;
            for (const Call &c : r.calls)
                for (int k=0; k<c.n; ++k)
                    if (!(0x1p-100 <= c.a[k] && c.b[k] <= 0x1p20)) return 1;
        }
        nrec += (int64_t)recs[i].size();
        if (nrec > 30000000) return 1;
    }
    if (const char *dp = getenv("XCOVER_DUMP")) {
        // opt-in debug output for the independent decoder: the box and, for P records, the leftover obligation
        FILE *df = std::fopen(dp, "w");
        if (!df) return 2;
        for (size_t i = 0; i < tasks.size(); i++)
            for (const Rec &r : recs[i]) {
                std::fprintf(df, "%zu %s %c", i, r.addr.empty() ? "-" : r.addr.c_str(), r.kind);
                for (int k = 0; k < 10; k++) std::fprintf(df, " %d %d", (int)r.x.lo[k], (int)r.x.hi[k]);
                if (r.kind == 'P') {
                    std::fprintf(df, " rest %zu", r.rest.size());
                    for (const Ob &q : r.rest) {
                        std::fprintf(df, " %d %a ", (int)q.ao, q.a);
                        if (std::isinf(q.b)) std::fprintf(df, "inf"); else std::fprintf(df, "%a", q.b);
                        std::fprintf(df, " %d", (int)q.bo);
                    }
                }
                std::fprintf(df, "\n");
            }
        if (std::fclose(df) != 0) return 2;
    }
    // replay, in parallel over a flat list
    std::vector<std::pair<int, int>> all;
    for (size_t i = 0; i < tasks.size(); i++)
        for (size_t j = 0; j < recs[i].size(); j++) all.push_back({(int)i, (int)j});
    std::atomic<size_t> next{0};
    std::atomic<int64_t> bad{0}, ncalls{0};
    std::vector<std::array<int64_t, 128>> cnt(cfg.threads);
    for (auto &c : cnt) c.fill(0);
    {
        Box b{};
        for (int k = 0; k < 10; k++) b.lo[k] = 4.0, b.hi[k] = 5.0;
        double g;
        (void)l5n::fu(b.lo, b.hi), (void)l5n::flat_phi(b.lo, b.hi), (void)l5n::th_closed(b.lo, b.hi, &g);
        tm4::init();
    }
    const double t0 = now();
    std::vector<std::thread> th;
    for (int w = 0; w < cfg.threads; w++)
        th.emplace_back([&, w]() {
            try {
                if (!fp_env_ok() || fegetround()!=FE_TONEAREST) throw 6;
                scale_warning = 0;
                const char *control = std::getenv("D4_TEST_FENV");
                if (feclearexcept(FE_ALL_EXCEPT) != 0) throw 6;
                if (control) exception_control(control);
                Eval e;
                for (;;) {
                    const size_t i = next.fetch_add(16);
                    if (i >= all.size()) break;
                    // values of up to four boxes per engine call (one lane each), then the predicates
                    const size_t end = std::min(all.size(), i + 16);
                    Box bs[16];
                    Val vs[16];
                    int need[16], nn = 0;
                    for (size_t q = i; q < end; q++) {
                        const Rec &r = recs[all[q].first][all[q].second];
                        tobox(r.x, bs[q - i]);
                        if (box_valid(bs[q - i]) && needs_val(r, bs[q - i])) need[nn++] = (int)(q - i);
                    }
                    for (int a = 0; a < nn; a += 4) {
                        Box b4[4];
                        Val v4[4];
                        const int m = std::min(4, nn - a);
                        for (int l = 0; l < m; l++) b4[l] = bs[need[a + l]];
                        values_of(e, m, b4, v4);
                        for (int l = 0; l < m; l++) vs[need[a + l]] = v4[l];
                    }
                    for (size_t q = i; q < end; q++) {
                        const Rec &r = recs[all[q].first][all[q].second];
                        if (replay_rec(e, r, bs[q - i], vs[q - i])) cnt[w][(int)r.kind]++, ncalls += (int64_t)r.calls.size();
                        else bad++;
                    }
                }
                // No exception or magnitude flag raised on an unused lane is ignored.
                const int fatal = fetestexcept(FE_OVERFLOW | FE_INVALID | FE_DIVBYZERO);
                if (fatal || scale_warning || fegetround()!=FE_TONEAREST) {
                    std::fprintf(stderr, "REJECT worker %d flags %d scale %u\n",w,fatal,scale_warning);
                    throw 6;
                }
            } catch (...) {
                bad += 1000000000;
            }
        });
    for (auto &t : th) t.join();
    const double secs = now() - t0;
    std::array<int64_t, 128> tot{};
    for (auto &c : cnt)
        for (int k = 0; k < 128; k++) tot[k] += c[k];
    std::printf("records %lld sym %lld out %lld V %lld U01 %lld F01 %lld TH %lld G %lld PS %lld S %lld slab calls %lld failed %lld wall %.3f cpu %.2f\n",
                (long long)nrec, (long long)tot['0'], (long long)tot['1'], (long long)tot['2'], (long long)tot['3'], (long long)tot['4'],
                (long long)tot['5'], (long long)tot['6'], (long long)tot['P'], (long long)tot['S'], (long long)ncalls.load(), (long long)bad.load(), secs,
                (double)clock() / CLOCKS_PER_SEC);
    if (nrec != tot['0']+tot['1']+tot['2']+tot['4']+tot['5']+tot['6']+tot['X']+tot['P']+tot['S'] ||
        bad.load() != 0) { std::printf("CHECK FAILED\n"); return 1; }
    std::printf("CHECK PASSED tasks %zu: every branch closed and every recorded predicate reproduced\n", tasks.size());
    return 0;
}
}  // namespace
