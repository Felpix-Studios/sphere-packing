// Differential test of the C++ D7 module against recorded results of the Python verifier that earlier
// versions of the package shipped.
// Usage: d7_selftest CASES.jsonl CERT   (tests/data/d7_cases.jsonl, recorded from that verifier)
// Recomputes every case in C++ and requires exact equality with the Python result: floats by bit
// pattern (hex), Fractions as strings, Arb balls by exact midpoint and radius, exceptions by class
// and message. Exits 0 and prints D7 SELFTEST: PASS only if every case matches.
#include <flint/arf.h>
#include <flint/mag.h>

#include <algorithm>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>

#include "../D7/d7.hpp"
#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"

using namespace d7;
using js::Value;

static long failures = 0, checked = 0;
static std::map<std::string, long> per_fn, per_fn_bad;

static std::string fhex(double x) {
    uint64_t b;
    std::memcpy(&b, &x, 8);
    char buf[17];
    std::snprintf(buf, sizeof buf, "%016llx", (unsigned long long)b);
    return buf;
}
static double unhex(const std::string& h) {
    uint64_t b = std::stoull(h, nullptr, 16);
    double x;
    std::memcpy(&x, &b, 8);
    return x;
}
static Value H(double x) { return Value::str(fhex(x)); }
static Value S(const std::string& s) { return Value::str(s); }
static Value I(long long n) { return Value::integer(n); }
static Q q_of(const Value& v) { return Q::parse(v.as_str()); }

static std::string ball(const Arb& x) {
    if (!x.is_finite()) return "nonfinite:" + x.str();
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    arf_get_fmpz_2exp(m, e, arb_midref(x.v));
    char* a = fmpz_get_str(nullptr, 10, m);
    char* b = fmpz_get_str(nullptr, 10, e);
    std::string s = std::string(a) + "p" + b;
    flint_free(a); flint_free(b);
    arf_t r;
    arf_init(r);
    arf_set_mag(r, arb_radref(x.v));
    arf_get_fmpz_2exp(m, e, r);
    a = fmpz_get_str(nullptr, 10, m);
    b = fmpz_get_str(nullptr, 10, e);
    s += std::string("r") + a + "p" + b;
    flint_free(a); flint_free(b);
    arf_clear(r);
    fmpz_clear(m); fmpz_clear(e);
    return s;
}
static Value B(const Arb& x) { return S(ball(x)); }

static Arb arb_in(const Value& v) {  // [mid mantissa, mid exponent, rad mantissa, rad exponent]
    Arb r;
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    fmpz_set_str(m, v.at(0L).as_str().c_str(), 10);
    fmpz_set_str(e, v.at(1L).as_str().c_str(), 10);
    arf_set_fmpz_2exp(arb_midref(r.v), m, e);
    // The radius is a mag (30-bit mantissa, normalized). mag_set_fmpz_2exp_fmpz rounds a 30-bit value up by
    // one unit, so set the normalized mantissa and exponent directly, which is exact.
    fmpz_set_str(m, v.at(2L).as_str().c_str(), 10);
    fmpz_set_str(e, v.at(3L).as_str().c_str(), 10);
    if (fmpz_is_zero(m)) {
        mag_zero(arb_radref(r.v));
    } else {
        slong bits = (slong)fmpz_bits(m);
        if (bits > 30) throw py::RuntimeError("radius mantissa wider than a mag");
        MAG_MAN(arb_radref(r.v)) = (ulong)fmpz_get_ui(m) << (30 - bits);
        fmpz_add_si(MAG_EXPREF(arb_radref(r.v)), e, bits);
    }
    fmpz_clear(m); fmpz_clear(e);
    return r;
}
static double dbl(const Value& v) { return unhex(v.as_str()); }
static Value poly_out(const Poly& p) {
    Value a = Value::array();
    for (const auto& c : p) a.push(S(c.str()));
    return a;
}
static Block block_in(const Value& v) {
    Block b;
    for (const auto& F : v.arr) {
        Matrix m;
        for (const auto& row : F.arr) {
            std::vector<Q> r;
            for (const auto& x : row.arr) r.push_back(q_of(x));
            m.push_back(r);
        }
        b.push_back(m);
    }
    return b;
}
static Value matrix_out(const Matrix& m) {
    Value a = Value::array();
    for (const auto& row : m) {
        Value r = Value::array();
        for (const auto& x : row) r.push(S(x.str()));
        a.push(r);
    }
    return a;
}
static Value blocks_out(const std::vector<Block>& Bs) {
    Value a = Value::array();
    for (const auto& blk : Bs) {
        Value b = Value::array();
        for (const auto& F : blk) b.push(matrix_out(F));
        a.push(b);
    }
    return a;
}
static QT3 qt3_in(const Value& v) {
    int n0 = (int)v.size(), n1 = (int)v.at(0L).size(), n2 = (int)v.at(0L).at(0L).size();
    QT3 C(n0, n1, n2);
    for (int i = 0; i < n0; i++)
        for (int j = 0; j < n1; j++)
            for (int k = 0; k < n2; k++) C(i, j, k) = q_of(v.at(i).at(j).at(k));
    return C;
}
static Value qt3_out(const QT3& C) {
    Value a = Value::array();
    for (int i = 0; i < C.n[0]; i++) {
        Value p = Value::array();
        for (int j = 0; j < C.n[1]; j++) {
            Value r = Value::array();
            for (int k = 0; k < C.n[2]; k++) r.push(S(C(i, j, k).str()));
            p.push(r);
        }
        a.push(p);
    }
    return a;
}
static T3 t3_in(const Value& v) {
    T3 t((int)v.at("shape").at(0L).as_i64(), (int)v.at("shape").at(1L).as_i64(), (int)v.at("shape").at(2L).as_i64());
    for (size_t i = 0; i < t.a.size(); i++) t.a[i] = unhex(v.at("bits").at((long)i).as_str());
    return t;
}
static Value t3_out(const T3& t) {
    Value o = Value::object();
    Value sh = Value::array();
    for (int i = 0; i < 3; i++) sh.push(I(t.n[i]));
    o.set("shape", sh);
    Value bits = Value::array();
    for (double x : t.a) bits.push(H(x));
    o.set("bits", bits);
    return o;
}
static Value q_array(const std::vector<Q>& v) {
    Value a = Value::array();
    for (const auto& x : v) a.push(S(x.str()));
    return a;
}

struct Env {
    Cert cert;
    Arb R, R_sq;
    std::vector<Poly> H_Bs;
    std::vector<Q> c_Bs;
    std::map<std::array<long, 3>, std::unique_ptr<Context>> ctxs;
};
static Env env;

static Context& context_for(const Value& part, const std::string& cert_path) {
    std::array<long, 3> key = {part.at(0L).as_i64(), part.at(1L).as_i64(), part.at(2L).as_i64()};
    auto it = env.ctxs.find(key);
    if (it == env.ctxs.end()) {
        auto c = std::make_unique<Context>();
        init_context(*c, cert_path, key[0], key[1], key[2]);
        it = env.ctxs.emplace(key, std::move(c)).first;
    }
    return *it->second;
}

static Comp comp_in(const Value& v) {
    Comp c;
    c.kind = v.at(0L).as_str()[0];
    for (size_t i = 1; i < v.arr.size(); i++) c.idx.push_back(v.arr[i].as_i64());
    return c;
}

static std::string cert_path_arg;

static Value run_case(const std::string& fn, const Value& a) {
    if (fn == "gegenbauer_7d_rat") {
        Value out = Value::array();
        for (const auto& p : gegenbauer_7d_rat(a.at(0L).as_i64())) out.push(poly_out(p));
        return out;
    }
    if (fn == "legendre_polys_rat") {
        Value out = Value::array();
        for (const auto& p : d5::legendre_polys_rat(a.at(0L).as_i64())) out.push(poly_out(p));
        return out;
    }
    if (fn == "build_Q_k_3d_rat") {
        Dict3 Q3 = build_Q_k_3d_rat(a.at(0L).as_i64());
        std::vector<std::array<std::string, 4>> rows;
        std::vector<std::pair<std::array<long, 3>, std::string>> items;
        for (const auto& [k, c] : Q3) items.push_back({k, c.str()});
        // sorted(list of [a, b, e, str]): lexicographic on the list, ints then the string
        std::sort(items.begin(), items.end(), [](const auto& x, const auto& y) { return x.first != y.first ? x.first < y.first : x.second < y.second; });
        Value out = Value::array();
        for (const auto& [k, s] : items) {
            Value r = Value::array();
            for (int i = 0; i < 3; i++) r.push(I(k[i]));
            r.push(S(s));
            out.push(r);
        }
        return out;
    }
    if (fn == "build_RB_monomial_3d") return qt3_out(build_RB_monomial_3d(block_in(a.at(0L)), a.at(1L).as_i64()));
    if (fn == "build_HB_poly_rat") {
        auto [H, c] = d5::build_HB_poly_rat(block_in(a.at(0L)), a.at(1L).as_i64());
        Value out = Value::array();
        out.push(poly_out(H));
        out.push(S(c.str()));
        return out;
    }
    if (fn == "V7_arb") return B(V7_arb(arb_in(a.at(0L))));
    if (fn == "S7_poly_coeffs_arb") {
        Value out = Value::array();
        for (const auto& c : S7_poly_coeffs_arb(arb_in(a.at(0L)))) out.push(B(c));
        return out;
    }
    if (fn == "S7_point_arb") return B(S7_point_arb(arb_in(a.at(0L)), arb_in(a.at(1L))));
    if (fn == "G7_arb") return B(G7_arb(arb_in(a.at(0L)), arb_in(a.at(1L)), arb_in(a.at(2L))));
    if (fn == "H7_arb") return B(H7_arb(arb_in(a.at(0L)), arb_in(a.at(1L)), arb_in(a.at(2L))));
    if (fn == "G7_endpoint_arb") return B(G7_endpoint_arb(arb_in(a.at(0L)), a.at(1L).as_i64(), arb_in(a.at(2L))));
    if (fn == "H7_endpoint_arb") return B(H7_endpoint_arb(arb_in(a.at(0L)), a.at(1L).as_i64(), arb_in(a.at(2L))));
    if (fn == "Pi7_2_arb_point") return B(Pi7_2_arb_point(arb_in(a.at(0L)), arb_in(a.at(1L)), arb_in(a.at(2L)), arb_in(a.at(3L))));
    if (fn == "Pi7_2_grad_arb_box") {
        auto g = Pi7_2_grad_arb_box(arb_in(a.at(0L)), arb_in(a.at(1L)), arb_in(a.at(2L)), arb_in(a.at(3L)));
        if (!g) return Value::null();
        Value out = Value::array();
        for (const auto& x : *g) out.push(B(x));
        return out;
    }
    if (fn == "Pi7_2_lower_corner_f64") return H(Pi7_2_lower_corner_f64(dbl(a.at(0L)), dbl(a.at(1L)), dbl(a.at(2L)), arb_in(a.at(3L))));
    if (fn == "Pi7_2_upper_corner_f64") return H(Pi7_2_upper_corner_f64(dbl(a.at(0L)), dbl(a.at(1L)), dbl(a.at(2L)), arb_in(a.at(3L))));
    if (fn == "legal_threshold_lower") return H(legal_threshold_lower(dbl(a.at(0L)), dbl(a.at(1L))));
    if (fn == "pi7_3_ub_arb_on_u_box") {
        const Value &d = a.at(0L), &lo = a.at(1L), &hi = a.at(2L), &t = a.at(3L);
        std::optional<double> target;
        if (!t.is_null()) target = dbl(t);
        return H(pi7_3_ub_arb_on_u_box(dbl(d.at(0L)), dbl(d.at(1L)), dbl(d.at(2L)), dbl(lo.at(0L)), dbl(hi.at(0L)), dbl(lo.at(1L)), dbl(hi.at(1L)),
                                       dbl(lo.at(2L)), dbl(hi.at(2L)), env.R, env.R_sq, target));
    }
    if (fn == "check_radial_pocket_on_u_box") {
        const Value& u = a.at(3L);
        return Value::boolean(check_radial_pocket_on_u_box(dbl(a.at(0L)), dbl(a.at(1L)), dbl(a.at(2L)), dbl(u.at(0L)), dbl(u.at(1L)), dbl(u.at(2L)),
                                                           dbl(u.at(3L)), dbl(u.at(4L)), dbl(u.at(5L)), env.R, env.R_sq, a.at(4L).as_i64()));
    }
    if (fn == "build_P_rect") {
        PRect pr = build_P_rect(env.R, env.cert.shells, env.cert.d_end_basis, env.cert.rs, env.cert.D, env.cert.As, env.H_Bs, a.at(0L).as_i64(), a.at(1L).as_i64());
        Value out = Value::array();
        out.push(qt3_out(pr.C));
        Value root = Value::array();
        for (const auto& x : pr.root) root.push(S(x.str()));
        out.push(root);
        return out;
    }
    if (fn == "build_T_shell") {
        std::vector<QT3> RB;
        for (size_t j = 0; j < env.cert.shells.size(); j++) RB.push_back(build_RB_monomial_3d(env.cert.Bs[j], env.cert.degs[j]));
        TShell ts = build_T_shell(env.cert.shells, env.cert.degs, RB, a.at(0L).as_i64());
        Value out = Value::array();
        out.push(qt3_out(ts.C_b));
        out.push(S(ts.d_lo.str()));
        out.push(S(ts.d_hi.str()));
        out.push(S(ts.umax.str()));
        out.push(S(ts.umax_box.str()));
        return out;
    }
    if (fn == "split_interval") {
        Value out = Value::array();
        for (const auto& [x, y] : split_interval(q_of(a.at(0L)), q_of(a.at(1L)), a.at(2L).as_i64())) {
            Value r = Value::array();
            r.push(S(x.str()));
            r.push(S(y.str()));
            out.push(r);
        }
        return out;
    }
    if (fn == "component_list") {
        Value out = Value::array();
        for (const auto& c : component_list(env.cert, a.at(0L).as_i64(), a.at(1L).as_i64(), a.at(2L).as_i64())) out.push(comp_json(c));
        return out;
    }
    if (fn == "density_check") {
        auto [cell, dens] = density_check(q_of(a.at(0L)), q_of(a.at(1L)), q_of(a.at(2L)));
        Value out = Value::array();
        out.push(B(cell));
        out.push(B(dens));
        return out;
    }
    if (fn == "tensor3_monomial_to_bernstein_f64_with_err") {
        const Value& b = a.at(1L);
        auto [T, e] = d5::tensor3_monomial_to_bernstein_f64_with_err(qt3_in(a.at(0L)), d5::frac_to_arb(q_of(b.at(0L))), d5::frac_to_arb(q_of(b.at(1L))),
                                                                      d5::frac_to_arb(q_of(b.at(2L))), d5::frac_to_arb(q_of(b.at(3L))),
                                                                      d5::frac_to_arb(q_of(b.at(4L))), d5::frac_to_arb(q_of(b.at(5L))));
        Value out = Value::array();
        out.push(t3_out(T));
        out.push(H(e));
        return out;
    }
    if (fn == "split_bernstein_axis_f64") {
        d5::Split sp = d5::split_bernstein_axis_f64(t3_in(a.at(0L)), dbl(a.at(1L)), (int)a.at(2L).as_i64());
        Value out = Value::array();
        out.push(t3_out(sp.left));
        out.push(t3_out(sp.right));
        out.push(H(sp.err));
        return out;
    }
    if (fn == "clip_bernstein_right_f64" || fn == "clip_bernstein_left_by_len_f64") {
        T3 B3 = t3_in(a.at(0L));
        auto r = fn == "clip_bernstein_right_f64" ? d5::clip_bernstein_right_f64(B3, dbl(a.at(1L)), (int)a.at(2L).as_i64(), dbl(a.at(3L)))
                                                  : d5::clip_bernstein_left_by_len_f64(B3, dbl(a.at(1L)), (int)a.at(2L).as_i64(), dbl(a.at(3L)));
        Value out = Value::array();
        out.push(t3_out(r.first));
        out.push(H(r.second));
        return out;
    }
    if (fn == "mvt_upper") {
        const Value& bd = a.at(2L);
        std::array<std::pair<Q, Q>, 3> bounds;
        for (int i = 0; i < 3; i++) bounds[i] = {q_of(bd.at(i).at(0L)), q_of(bd.at(i).at(1L))};
        std::array<Arb, 3> grad = {arb_in(a.at(3L).at(0L)), arb_in(a.at(3L).at(1L)), arb_in(a.at(3L).at(2L))};
        return H(d5::mvt_upper(t3_in(a.at(0L)), dbl(a.at(1L)), bounds, grad, arb_in(a.at(4L))));
    }
    if (fn == "outward_sums") {
        std::vector<double> v;
        for (const auto& x : a.at(0L).arr) v.push_back(dbl(x));
        // outward sums over a variable number of terms: fold with the same two-term rule the checker uses
        auto up = [&]() {
            double t = 0.0;
            for (double x : v) {
                double raw = t + x;
                if (!std::isfinite(raw)) throw py::ArithmeticError("nonfinite raw sum");
                t = py::nextafter(raw, INFINITY);
                if (!std::isfinite(t)) throw py::ArithmeticError("nonfinite rounded sum");
            }
            return t;
        };
        auto dn = [&]() {
            double t = 0.0;
            for (double x : v) {
                double raw = t + x;
                if (!std::isfinite(raw)) throw py::ArithmeticError("nonfinite raw sum");
                t = py::nextafter(raw, -INFINITY);
                if (!std::isfinite(t)) throw py::ArithmeticError("nonfinite rounded sum");
            }
            return t;
        };
        // also through the real d5 functions for 1 to 5 operands
        double u2 = 0, l2 = 0;
        switch (v.size()) {
            case 1: u2 = d5::outward_upper_sum({v[0]}); l2 = d5::outward_lower_sum({v[0]}); break;
            case 2: u2 = d5::outward_upper_sum({v[0], v[1]}); l2 = d5::outward_lower_sum({v[0], v[1]}); break;
            case 3: u2 = d5::outward_upper_sum({v[0], v[1], v[2]}); l2 = d5::outward_lower_sum({v[0], v[1], v[2]}); break;
            case 4: u2 = d5::outward_upper_sum({v[0], v[1], v[2], v[3]}); l2 = d5::outward_lower_sum({v[0], v[1], v[2], v[3]}); break;
            default: u2 = d5::outward_upper_sum({v[0], v[1], v[2], v[3], v[4]}); l2 = d5::outward_lower_sum({v[0], v[1], v[2], v[3], v[4]}); break;
        }
        if (fhex(u2) != fhex(up()) || fhex(l2) != fhex(dn())) throw py::RuntimeError("outward sum helpers disagree");
        Value out = Value::array();
        out.push(H(u2));
        out.push(H(l2));
        return out;
    }
    if (fn == "directed_float") {
        Q q = q_of(a.at(0L));
        Value out = Value::array();
        out.push(H(d5::directed_float(q, true)));
        out.push(H(d5::directed_float(q, false)));
        return out;
    }
    if (fn == "arb_endpoint_f64") {
        Arb x = arb_in(a.at(0L));
        Value out = Value::array();
        out.push(H(d5::arb_upper_f64(x)));
        out.push(H(d5::arb_lower_f64(x)));
        return out;
    }
    if (fn == "clip_length") {
        auto [len, end] = d5::clip_length(q_of(a.at(0L)), q_of(a.at(1L)), q_of(a.at(2L)), a.at(3L).b);
        Value out = Value::array();
        out.push(H(len));
        out.push(S(end.str()));
        return out;
    }
    if (fn == "exact_ldlt_psd") {
        Matrix m;
        for (const auto& row : a.at(0L).arr) {
            std::vector<Q> r;
            for (const auto& x : row.arr) r.push_back(q_of(x));
            m.push_back(r);
        }
        d5::exact_ldlt_psd(m, a.at(1L).as_str());
        return S("ok");
    }
    if (fn == "verify_condition_D") {
        std::string tag = a.at(0L).as_str();
        std::vector<Q> cb = env.c_Bs;
        if (tag != "cert") {
            Q delta = Q::parse(tag.substr(tag.find('+') + 1));
            if (tag.rfind("cb0+", 0) == 0) cb[0] = cb[0] + delta;
            else cb.back() = cb.back() + delta;
        }
        Value res = verify_condition_D(env.R, env.cert.shells, env.cert.d_end_basis, env.cert.rs, env.cert.As, env.cert.z, cb);
        Value out = Value::array();
        out.push(res.at("passed"));
        out.push(H(res.at("max_upper_bound").f));
        out.push(res.at("boxes"));
        return out;
    }
    if (fn == "parse_certificate") {
        const char* t = std::getenv("TMPDIR");
        std::string path = std::string(t && *t ? t : "/tmp") + "/d7selftest_cert.json";
        util::write_file(path, a.at(0L).as_str());
        Cert c;
        try {
            c = parse_certificate(path);
        } catch (...) {
            util::remove_file(path);
            throw;
        }
        util::remove_file(path);
        Value dig = Value::array();
        dig.push(S(c.sha256));
        dig.push(S(c.R_sq.str()));
        dig.push(q_array(c.shells));
        dig.push(S(c.d_end_basis.str()));
        Value dg = Value::array();
        for (long d : c.degs) dg.push(I(d));
        dig.push(dg);
        dig.push(I(c.D));
        Value rs = Value::array();
        for (long d : c.rs) rs.push(I(d));
        dig.push(rs);
        dig.push(S(c.t.str()));
        dig.push(S(c.claimed_U7.str()));
        dig.push(S(c.claimed_dens.str()));
        dig.push(matrix_out(c.M0));
        Value As = Value::array();
        for (const auto& A : c.As) As.push(matrix_out(A));
        dig.push(As);
        dig.push(blocks_out(c.Bs));
        dig.push(q_array(c.z));
        return S(js::dump(dig));
    }
    if (fn == "component_box") {
        Context& ctx = context_for(a.at(0L), cert_path_arg);
        std::array<Q, 6> box = component_box(ctx, comp_in(a.at(1L)));
        Value out = Value::array();
        for (const auto& x : box) out.push(S(x.str()));
        return out;
    }
    if (fn == "run_component") {
        std::unique_ptr<Context> own;
        Context* ctxp = nullptr;
        if (a.size() > 2) {  // a mutated certificate, given as text
            const char* t = std::getenv("TMPDIR");
            std::string path = std::string(t && *t ? t : "/tmp") + "/d7selftest_mut.json";
            util::write_file(path, a.at(2L).as_str());
            own = std::make_unique<Context>();
            try {
                init_context(*own, path, a.at(0L).at(0L).as_i64(), a.at(0L).at(1L).as_i64(), a.at(0L).at(2L).as_i64());
            } catch (...) {
                util::remove_file(path);
                throw;
            }
            util::remove_file(path);
            ctxp = own.get();
        } else {
            ctxp = &context_for(a.at(0L), cert_path_arg);
        }
        Context& ctx = *ctxp;
        Value rec = run_component(ctx, comp_in(a.at(1L)));
        Value out = Value::object();
        for (size_t i = 0; i < rec.keys.size(); i++) {
            const std::string& k = rec.keys[i];
            if (k == "seconds" || k == "worker_certificate_sha256" || k == "worker_verifier_sha256") continue;
            out.set(k, rec.vals[i].is_float() ? H(rec.vals[i].f) : rec.vals[i]);
        }
        return out;
    }
    throw py::RuntimeError("unknown case function " + fn);
}

int main(int argc, char** argv) {
    if (argc != 3) { std::cerr << "usage: d7_selftest CASES.jsonl CERT\n"; return 2; }
    cert_path_arg = argv[2];
    return cli::run_main([&]() -> int {
        init_module();
        env.cert = parse_certificate(argv[2]);
        env.R_sq = d5::frac_to_arb(env.cert.R_sq);
        env.R = env.R_sq.sqrt();
        for (size_t j = 0; j < env.cert.shells.size(); j++) {
            auto [Hj, cj] = d5::build_HB_poly_rat(env.cert.Bs[j], env.cert.degs[j]);
            env.H_Bs.push_back(Hj);
            env.c_Bs.push_back(cj);
        }
        std::ifstream in(argv[1]);
        std::string line;
        while (std::getline(in, line)) {
            if (line.empty()) continue;
            Value row = js::parse(line);
            const std::string& fn = row.at("fn").as_str();
            Value got;
            try {
                got = run_case(fn, row.at("args"));
            } catch (const py::Exception& e) {
                got = S(std::string("error:") + e.type_name() + ":" + e.what());
            }
            checked++;
            per_fn[fn]++;
            // build_Q_k and friends return JSON arrays; compare with Python == semantics
            if (!js::equal(got, row.at("out"))) {
                failures++;
                per_fn_bad[fn]++;
                if (failures <= 25) std::cerr << "MISMATCH " << fn << "\n  args " << js::dump(row.at("args")).substr(0, 400) << "\n  got  " << js::dump(got).substr(0, 600)
                                              << "\n  want " << js::dump(row.at("out")).substr(0, 600) << "\n";
            }
        }
        for (const auto& [fn, n] : per_fn) std::cout << "  " << fn << ": " << n << " cases, " << per_fn_bad[fn] << " mismatches\n";
        std::cout << "D7 SELFTEST: " << (failures ? "FAIL" : "PASS") << " (" << checked << " cases, " << failures << " mismatches)" << std::endl;
        return failures ? 1 : 0;
    });
}
