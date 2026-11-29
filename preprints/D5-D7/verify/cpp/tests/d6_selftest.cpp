// Differential test of the D6 checker (verify/cpp/D6) against recorded results of the Python checker
// that earlier versions of the package shipped.
// Usage: d6_selftest CASES.json   (tests/data/d6_cases.json, recorded from that checker)
// Exits 0 and prints D6 SELFTEST: PASS only if every case matches exactly: floats by bit pattern,
// Fractions as strings, Arb balls by exact midpoint and radius, tensors entry by entry, errors by
// the Python exception class.
#include <flint/arb.h>
#include <flint/arf.h>
#include <flint/mag.h>

#include <cstdio>
#include <cstring>
#include <iostream>
#include <map>

#include "../D6/d6.hpp"
#include "../common/json.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"

using namespace d6;
using js::Value;

static std::map<std::string, long> checked_by, failed_by;
static long failures = 0, checked = 0;

static void expect(const std::string& op, const std::string& what, const std::string& got, const std::string& want) {
    checked++;
    checked_by[op]++;
    if (got != want) {
        failures++;
        failed_by[op]++;
        if (failures <= 40) std::cerr << "MISMATCH " << op << " " << what << "\n  got  " << got.substr(0, 400) << "\n  want " << want.substr(0, 400) << "\n";
    }
}

static double unhex(const std::string& h) {
    uint64_t b = std::stoull(h, nullptr, 16);
    double x;
    std::memcpy(&x, &b, 8);
    return x;
}
static std::string fhex(double x) {
    uint64_t b;
    std::memcpy(&b, &x, 8);
    char buf[17];
    std::snprintf(buf, sizeof buf, "%016llx", (unsigned long long)b);
    return buf;
}

template <class F>
static std::string guarded(F f) {
    try {
        return f();
    } catch (const py::Exception& e) {
        return std::string("error:") + e.type_name();
    }
}

// Canonical text of a ball, as the recording script wrote it.
static std::string ball(const Arb& x) {
    std::string out;
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    auto fmt = [&](const arf_t v) {
        arf_get_fmpz_2exp(m, e, v);
        char* a = fmpz_get_str(nullptr, 10, m);
        char* b = fmpz_get_str(nullptr, 10, e);
        std::string s = std::string(a) + "p" + b;
        flint_free(a);
        flint_free(b);
        return s;
    };
    const arf_struct* mid = arb_midref(x.v);
    if (arf_is_nan(mid)) out = "N";
    else if (arf_is_inf(mid)) out = arf_sgn(mid) > 0 ? "+I" : "-I";
    else out = fmt(mid);
    out += "r";
    if (mag_is_inf(arb_radref(x.v))) out += "inf";
    else {
        arf_t r;
        arf_init(r);
        arf_set_mag(r, arb_radref(x.v));
        out += fmt(r);
        arf_clear(r);
    }
    fmpz_clear(m); fmpz_clear(e);
    return out;
}

static Arb decode_ball(const std::string& s) {
    size_t r = s.find('r');
    std::string mid = s.substr(0, r), rad = s.substr(r + 1);
    Arb out;
    auto parse2exp = [](const std::string& t, fmpz_t m, fmpz_t e) {
        size_t p = t.find('p');
        fmpz_set_str(m, t.substr(0, p).c_str(), 10);
        fmpz_set_str(e, t.substr(p + 1).c_str(), 10);
    };
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    if (mid == "N") arf_nan(arb_midref(out.v));
    else if (mid == "+I") arf_pos_inf(arb_midref(out.v));
    else if (mid == "-I") arf_neg_inf(arb_midref(out.v));
    else {
        parse2exp(mid, m, e);
        arf_set_fmpz_2exp(arb_midref(out.v), m, e);
    }
    if (rad == "inf") mag_inf(arb_radref(out.v));
    else {
        parse2exp(rad, m, e);
        // exact: the radius is a 30-bit mantissa (mag_set_fmpz_2exp_fmpz would round up by one unit)
        mag_set_ui_2exp_si(arb_radref(out.v), fmpz_get_ui(m), fmpz_get_si(e));
    }
    fmpz_clear(m); fmpz_clear(e);
    return out;
}

static T3 decode_tensor(const Value& t) {
    const Value& sh = t.at("shape");
    T3 out((int)sh.at(0L).as_i64(), (int)sh.at(1L).as_i64(), (int)sh.at(2L).as_i64());
    const Value& d = t.at("data");
    for (size_t i = 0; i < d.arr.size(); i++) out.a[i] = unhex(d.arr[i].s);
    return out;
}

static std::string tensor_out(const T3& a) {
    std::string s;
    for (double x : a.a) s += fhex(x);
    return s;
}

// Canonical text of a stage result, as the recording script wrote it: floats by bit pattern, json.dumps with sorted keys.
static Value canon_value(const Value& v) {
    if (v.is_float()) {
        Value o = Value::object();
        o.set("f64", Value::str(fhex(v.f)));
        return o;
    }
    if (v.is_array()) {
        Value a = Value::array();
        for (const auto& x : v.arr) a.push(canon_value(x));
        return a;
    }
    if (v.is_object()) {
        Value o = Value::object();
        for (size_t i = 0; i < v.keys.size(); i++) o.set(v.keys[i], canon_value(v.vals[i]));
        return o;
    }
    return v;
}
static std::string canon(const Value& v) {
    js::DumpOptions o;
    o.sort_keys = true;
    return js::dump(canon_value(v), o);
}
template <class F>
static std::string guarded_msg(F f) {
    try {
        return f();
    } catch (const py::Exception& e) {
        return std::string("error:") + e.type_name() + ":" + e.what();
    }
}
static Matrix decode_matrix(const Value& m) {
    Matrix M;
    for (const auto& row : m.arr) { std::vector<Q> r; for (const auto& x : row.arr) r.push_back(Q::parse(x.s)); M.push_back(r); }
    return M;
}

static Arb ratio_arb(const std::string& q) { return frac_to_arb(Q::parse(q)); }

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "usage: d6_selftest CASES.json\n"; return 2; }
    Value root = js::parse(util::read_file(argv[1]));
    init_module();
    py::require(py::ctx.prec == root.at("prec").as_i64(), "precision differs from the generator");
    for (const Value& c : root.at("cases").arr) {
        const std::string op = c.at("op").s;
        const std::string want = c.at("want").s;
        std::string got;
        if (op == "arb_upper") got = guarded([&] { return fhex(arb_upper_f64(decode_ball(c.at("ball").s))); });
        else if (op == "arb_lower") got = guarded([&] { return fhex(arb_lower_f64(decode_ball(c.at("ball").s))); });
        else if (op == "fraction_upper") got = guarded([&] { return fhex(fraction_upper_f64(Q::parse(c.at("q").s))); });
        else if (op == "fraction_lower") got = guarded([&] { return fhex(fraction_lower_f64(Q::parse(c.at("q").s))); });
        else if (op == "outward_sum" || op == "bounded_scale") {
            std::vector<double> v;
            for (const auto& x : c.at("values").arr) v.push_back(unhex(x.s));
            got = guarded([&] { return fhex(op == "outward_sum" ? outward_sum(v) : bounded_scale(v)); });
        } else if (op == "arb_box") {
            got = guarded([&] { return ball(arb_box(unhex(c.at("lo").s), unhex(c.at("hi").s))); });
        } else if (op == "coefficient_scale") {
            T3 t = decode_tensor(c.at("tensor"));
            double e = unhex(c.at("err").s);
            got = guarded([&] { return fhex(coefficient_scale(t, e)); });
        } else if (op == "outward_max_plus_error") {
            T3 t = decode_tensor(c.at("tensor"));
            double e = unhex(c.at("err").s);
            got = guarded([&] { return fhex(outward_max_plus_error(t, e)); });
        } else if (op == "split" || op == "clip_right" || op == "clip_left") {
            T3 t = decode_tensor(c.at("tensor"));
            double e = unhex(c.at("err").s), tt = unhex(c.at("t").s);
            int axis = (int)c.at("axis").as_i64();
            got = guarded([&]() -> std::string {
                if (op == "split") {
                    Split s = split_bernstein_axis_f64(t, e, axis);
                    return "ok:" + tensor_out(s.left) + ":" + tensor_out(s.right) + ":" + fhex(s.err);
                }
                auto r = op == "clip_right" ? clip_bernstein_right_f64(t, e, axis, tt) : clip_bernstein_left_by_len_f64(t, e, axis, tt);
                return "ok:" + tensor_out(r.first) + ":" + fhex(r.second);
            });
        } else if (op == "convert") {
            const Value& dims = c.at("dims");
            int d0 = (int)dims.at(0L).as_i64(), d1 = (int)dims.at(1L).as_i64(), d2 = (int)dims.at(2L).as_i64();
            QT3 C(d0 + 1, d1 + 1, d2 + 1);
            size_t idx = 0;
            for (int i = 0; i <= d0; i++)
                for (int j = 0; j <= d1; j++)
                    for (int k = 0; k <= d2; k++) C(i, j, k) = Q::parse(c.at("coeffs").arr[idx++].s);
            std::vector<Arb> b;
            for (const auto& x : c.at("bounds").arr) b.push_back(ratio_arb(x.s));
            got = guarded([&]() -> std::string {
                auto r = tensor3_monomial_to_bernstein_f64_with_err(C, b[0], b[1], b[2], b[3], b[4], b[5]);
                return "ok:(" + std::to_string(r.first.n[0]) + ", " + std::to_string(r.first.n[1]) + ", " + std::to_string(r.first.n[2]) + "):" +
                       tensor_out(r.first) + ":" + fhex(r.second);
            });
        } else if (op == "gegenbauer") {
            auto P = gegenbauer_6d_rat(c.at("D").as_i64());
            Value a = Value::array();
            for (const auto& p : P) { Value row = Value::array(); for (const auto& x : p) row.push(Value::str(x.str())); a.push(row); }
            got = js::dump(a);
        } else if (op == "build_RB" || op == "build_HB") {
            long deg = c.at("deg").as_i64();
            Block blk;
            for (const auto& m : c.at("blk").arr) {
                Matrix M;
                for (const auto& row : m.arr) { std::vector<Q> rr; for (const auto& x : row.arr) rr.push_back(Q::parse(x.s)); M.push_back(rr); }
                blk.push_back(M);
            }
            if (op == "build_RB") {
                QT3 T = build_RB_monomial_3d(blk, deg);
                Value a = Value::array();
                for (int i = 0; i < T.n[0]; i++) {
                    Value pl = Value::array();
                    for (int j = 0; j < T.n[1]; j++) {
                        Value row = Value::array();
                        for (int k = 0; k < T.n[2]; k++) row.push(Value::str(T(i, j, k).str()));
                        pl.push(row);
                    }
                    a.push(pl);
                }
                got = js::dump(a);
            } else {
                auto [H, cc] = build_HB_poly_rat(blk, deg);
                Value a = Value::array();
                Value h = Value::array();
                for (const auto& x : H) h.push(Value::str(x.str()));
                a.push(h);
                a.push(Value::str(cc.str()));
                got = js::dump(a);
            }
        } else if (op == "V6" || op == "S6" || op == "G6" || op == "H6" || op == "Pi2" || op == "Pi2_lower" || op == "Pi2_upper" || op == "Pi2_grad") {
            Arb R2 = ratio_arb(c.at("Rsq").s), R = R2.sqrt();
            got = guarded([&]() -> std::string {
                if (op == "V6") return ball(V6_arb(R));
                if (op == "S6") return ball(S6_arb_point(Arb::from_double(unhex(c.at("d").s)), R));
                if (op == "G6") return ball(G6_arb(Arb::from_double(unhex(c.at("h").s)), Arb::from_double(unhex(c.at("x").s)), R));
                if (op == "H6") return ball(H6_arb(Arb::from_double(unhex(c.at("h").s)), Arb::from_double(unhex(c.at("x").s)), R));
                if (op == "Pi2_grad") {
                    Arb b1 = arb_box(unhex(c.at("box1").at(0L).s), unhex(c.at("box1").at(1L).s));
                    Arb b2 = arb_box(unhex(c.at("box2").at(0L).s), unhex(c.at("box2").at(1L).s));
                    Arb bu = arb_box(unhex(c.at("boxu").at(0L).s), unhex(c.at("boxu").at(1L).s));
                    auto g = Pi6_2_grad_arb_box(b1, b2, bu, R);
                    if (!g) return "none";
                    return ball((*g)[0]) + "|" + ball((*g)[1]) + "|" + ball((*g)[2]);
                }
                double d1 = unhex(c.at("d1").s), d2 = unhex(c.at("d2").s), u = unhex(c.at("u").s);
                if (op == "Pi2") return ball(Pi6_2_arb_point(Arb::from_double(d1), Arb::from_double(d2), Arb::from_double(u), R));
                if (op == "Pi2_lower") return fhex(Pi6_2_lower_corner_f64(d1, d2, u, R));
                return fhex(Pi6_2_upper_corner_f64(d1, d2, u, R));
            });
        } else if (op == "pi63" || op == "pi63_original") {
            Arb R2 = ratio_arb(c.at("Rsq").s), R = R2.sqrt();
            std::vector<double> a;
            for (const auto& x : c.at("args").arr) a.push_back(unhex(x.s));
            std::optional<double> target;
            if (!c.at("target").is_null()) target = unhex(c.at("target").s);
            got = guarded([&] {
                double r = op == "pi63" ? pi6_3_ub_arb_on_u_box(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], R, R2, target)
                                        : pi6_3_ub_arb_on_u_box_original(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], R, R2, target);
                return fhex(r);
            });
        } else if (op == "radial") {
            Arb R2 = ratio_arb(c.at("Rsq").s), R = R2.sqrt();
            std::vector<double> a;
            for (const auto& x : c.at("args").arr) a.push_back(unhex(x.s));
            long nodes = c.at("nodes").as_i64();
            got = guarded([&] { return std::string(check_radial_pocket_on_u_box(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], R, R2, nodes) ? "True" : "False"); });
        } else if (op == "stage_D" || op == "stage_P") {
            std::vector<Q> shells = {Q(107L, 50L), Q(111L, 50L), Q(123L, 50L)};
            Q endpoint(259L, 100L);
            std::vector<long> rs = {4, 4, 4, 4};
            Arb R2 = frac_to_arb(Q(167L, 100L)), R = R2.sqrt();
            if (op == "stage_D") {
                std::vector<Matrix> As = {decode_matrix(c.at("A0"))};
                std::vector<Q> z, cB;
                for (const auto& x : c.at("z").arr) z.push_back(Q::parse(x.s));
                for (const auto& x : c.at("cB").arr) cB.push_back(Q::parse(x.s));
                got = guarded_msg([&] { return "ok:" + canon(verify_condition_D(R, shells, endpoint, rs, As, z, cB)); });
            } else {
                std::vector<Matrix> As;
                for (const auto& m : c.at("As").arr) As.push_back(decode_matrix(m));
                std::vector<Poly> H;
                for (const auto& h : c.at("H").arr) { Poly p; for (const auto& x : h.arr) p.push_back(Q::parse(x.s)); H.push_back(p); }
                long Dd = c.at("D").as_i64();
                got = guarded_msg([&] { return "ok:" + canon(verify_condition_P(R, shells, endpoint, rs, Dd, As, H)); });
            }
        } else if (op == "ramp") {
            std::string s;
            for (double x : linspace_ramp(c.at("n").as_i64())) s += fhex(x);
            got = s;
        } else {
            std::cerr << "unknown op " << op << "\n";
            return 2;
        }
        expect(op, js::dump(c).substr(0, 160), got, want);
    }
    for (const auto& [op, n] : checked_by) std::cout << op << " " << n << (failed_by.count(op) ? " FAILED " + std::to_string(failed_by[op]) : "") << "\n";
    std::cout << checked << " cases, " << failures << " mismatches\n";
    if (failures) return 1;
    std::cout << "D6 SELFTEST: PASS\n";
    return 0;
}
