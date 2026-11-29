// Function-level differential test of the D5 checker against recorded results of the Python checker
// that earlier versions of the package shipped.
//   d5_unit_test CASES.json      (tests/data/d5_cases.json, recorded from that checker)
// Every case is recomputed with the C++ function of the same name and compared with the Python
// result: floats by bit pattern, Arb balls by exact midpoint and radius, Fractions as strings,
// tensors entry by entry, errors by class and message. Exits 0 and prints D5 UNIT TEST: PASS only
// if every case matches.
#include <cstdio>
#include <cstring>
#include <iostream>

#include "../D5/d5.hpp"
#include "../common/cli.hpp"
#include "../common/pyfloat.hpp"

using js::Value;
using py::Arb;
using py::Q;
using py::T3;

static long failures = 0, checked = 0, documented = 0;
static std::map<std::string, long> per_op, per_op_failed;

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

static std::string ball(const Arb& x) {
    if (!x.is_finite()) return "nonfinite:" + x.str();
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    arf_get_fmpz_2exp(m, e, arb_midref(x.v));
    char* ms = fmpz_get_str(nullptr, 10, m);
    char* es = fmpz_get_str(nullptr, 10, e);
    std::string s = std::string(ms) + "p" + es;
    flint_free(ms); flint_free(es);
    arf_t r;
    arf_init(r);
    arf_set_mag(r, arb_radref(x.v));
    arf_get_fmpz_2exp(m, e, r);
    ms = fmpz_get_str(nullptr, 10, m);
    es = fmpz_get_str(nullptr, 10, e);
    s += std::string("r") + ms + "p" + es;
    flint_free(ms); flint_free(es);
    arf_clear(r);
    fmpz_clear(m); fmpz_clear(e);
    return s;
}

// The inverse of ball(): "MpErMpE" or "nonfinite:<arb string>".
static Arb parse_ball(const std::string& s) {
    Arb x;
    if (s.rfind("nonfinite:", 0) == 0) {
        std::string body = s.substr(10);
        if (arb_set_str(x.v, body.c_str(), py::ctx.prec) != 0) arb_indeterminate(x.v);
        return x;
    }
    size_t r = s.find('r');
    std::string mid = s.substr(0, r), rad = s.substr(r + 1);
    auto split = [](const std::string& t, fmpz_t m, fmpz_t e) {
        size_t p = t.find('p');
        fmpz_set_str(m, t.substr(0, p).c_str(), 10);
        fmpz_set_str(e, t.substr(p + 1).c_str(), 10);
    };
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    split(mid, m, e);
    arf_set_fmpz_2exp(arb_midref(x.v), m, e);
    split(rad, m, e);
    // The radius is a mag: a mantissa of at most 30 bits times a power of two. mag_set_ui is exact for it
    // (arf_get_mag would round up by one unit).
    if (fmpz_bits(m) > 30 || fmpz_sgn(m) < 0) throw std::runtime_error("radius text is not a mag");
    mag_set_ui(arb_radref(x.v), fmpz_get_ui(m));
    mag_mul_2exp_fmpz(arb_radref(x.v), arb_radref(x.v), e);
    fmpz_clear(m); fmpz_clear(e);
    return x;
}

static T3 tensor_of(const Value& t) {
    const auto& shape = t.at("shape").arr;
    T3 out((int)shape[0].as_i64(), (int)shape[1].as_i64(), (int)shape[2].as_i64());
    const auto& data = t.at("data").arr;
    for (size_t i = 0; i < data.size(); i++) out.a[i] = unhex(data[i].s);
    return out;
}
static std::string tensor_out(const T3& t) {
    std::string s;
    for (double x : t.a) s += fhex(x);
    return s;
}


// The text of a condition D or P record, as the recording script rendered it.
static std::string render_stage(const Value& v) {
    switch (v.k) {
        case js::Kind::Bool: return v.b ? "true" : "false";
        case js::Kind::Float: return fhex(v.f);
        case js::Kind::Int: return v.num;
        case js::Kind::Array: {
            std::string s = "[";
            for (size_t i = 0; i < v.arr.size(); i++) s += (i ? "," : "") + render_stage(v.arr[i]);
            return s + "]";
        }
        case js::Kind::Object: {
            std::string s = "{";
            for (size_t i = 0; i < v.keys.size(); i++) s += (i ? "," : "") + v.keys[i] + ":" + render_stage(v.vals[i]);
            return s + "}";
        }
        default: throw std::runtime_error("render_stage: unsupported kind");
    }
}
static std::vector<Q> q_list(const Value& a) {
    std::vector<Q> out;
    for (const auto& x : a.arr) out.push_back(Q::parse(x.s));
    return out;
}
static std::vector<py::Matrix> matrices(const Value& a) {
    std::vector<py::Matrix> out;
    for (const auto& m : a.arr) {
        py::Matrix M;
        for (const auto& row : m.arr) M.push_back(q_list(row));
        out.push_back(M);
    }
    return out;
}

static Arb R_of(const Value& a) { return d5::frac_to_arb(Q::parse(a.at("R_sq").s)).sqrt(); }

static std::string run_op(const std::string& op, const Value& a) {
    if (op == "arb_upper") return fhex(d5::arb_upper_f64(parse_ball(a.at("ball").s)));
    if (op == "arb_lower") return fhex(d5::arb_lower_f64(parse_ball(a.at("ball").s)));
    if (op == "directed_up") return fhex(d5::directed_float(Q::parse(a.at("q").s), true));
    if (op == "directed_down") return fhex(d5::directed_float(Q::parse(a.at("q").s), false));
    if (op == "upper_sum" || op == "lower_sum") {
        std::vector<double> v;
        for (const auto& h : a.at("v").arr) v.push_back(unhex(h.s));
        bool up = op == "upper_sum";
        switch (v.size()) {
            case 1: return fhex(up ? d5::outward_upper_sum({v[0]}) : d5::outward_lower_sum({v[0]}));
            case 2: return fhex(up ? d5::outward_upper_sum({v[0], v[1]}) : d5::outward_lower_sum({v[0], v[1]}));
            case 3: return fhex(up ? d5::outward_upper_sum({v[0], v[1], v[2]}) : d5::outward_lower_sum({v[0], v[1], v[2]}));
            case 4: return fhex(up ? d5::outward_upper_sum({v[0], v[1], v[2], v[3]}) : d5::outward_lower_sum({v[0], v[1], v[2], v[3]}));
            default: return fhex(up ? d5::outward_upper_sum({v[0], v[1], v[2], v[3], v[4]}) : d5::outward_lower_sum({v[0], v[1], v[2], v[3], v[4]}));
        }
    }
    if (op == "upper_diff") return fhex(d5::outward_upper_difference(unhex(a.at("a").s), unhex(a.at("b").s)));
    if (op == "lower_diff") return fhex(d5::outward_lower_difference(unhex(a.at("a").s), unhex(a.at("b").s)));
    if (op == "clip_length") {
        auto r = d5::clip_length(Q::parse(a.at("lo").s), Q::parse(a.at("hi").s), Q::parse(a.at("cut").s), a.at("right").b);
        return fhex(r.first) + " " + r.second.str();
    }
    if (op == "coefficient_upper") return fhex(d5::coefficient_upper(tensor_of(a.at("tensor")), unhex(a.at("err").s)));
    if (op == "coefficient_lower") return fhex(d5::coefficient_lower(unhex(a.at("value").s), unhex(a.at("err").s)));
    if (op == "split") {
        auto s = d5::split_bernstein_axis_f64(tensor_of(a.at("tensor")), unhex(a.at("err").s), (int)a.at("axis").as_i64());
        return tensor_out(s.left) + "|" + tensor_out(s.right) + "|" + fhex(s.err);
    }
    if (op == "clip_right" || op == "clip_left") {
        T3 B = tensor_of(a.at("tensor"));
        double e = unhex(a.at("err").s), t = unhex(a.at("t").s);
        int axis = (int)a.at("axis").as_i64();
        auto r = op == "clip_right" ? d5::clip_bernstein_right_f64(B, e, axis, t) : d5::clip_bernstein_left_by_len_f64(B, e, axis, t);
        return tensor_out(r.first) + "|" + fhex(r.second);
    }
    if (op == "to_bernstein") {
        const auto& sh = a.at("shape").arr;
        py::QT3 C((int)sh[0].as_i64(), (int)sh[1].as_i64(), (int)sh[2].as_i64());
        size_t k = 0;
        for (int i = 0; i < C.n[0]; i++)
            for (int j = 0; j < C.n[1]; j++)
                for (int l = 0; l < C.n[2]; l++) C(i, j, l) = Q::parse(a.at("C").arr[k++].s);
        std::vector<Arb> e;
        for (const auto& pr : a.at("ends").arr) for (int s = 0; s < 2; s++) e.push_back(d5::frac_to_arb(Q::parse(pr.at((long)s).s)));
        auto r = d5::tensor3_monomial_to_bernstein_f64_with_err(C, e[0], e[1], e[2], e[3], e[4], e[5]);
        return tensor_out(r.first) + "|" + fhex(r.second);
    }
    if (op == "V5") return ball(d5::V5_arb(R_of(a)));
    if (op == "S5coeffs") {
        std::string s;
        for (const auto& c : d5::S5_poly_coeffs_arb(R_of(a))) s += (s.empty() ? "" : " ") + ball(c);
        return s;
    }
    if (op == "Pi5_2_point") return ball(d5::Pi5_2_arb_point(Arb::from_double(unhex(a.at("d1").s)), Arb::from_double(unhex(a.at("d2").s)), Arb::from_double(unhex(a.at("u").s)), R_of(a)));
    if (op == "Pi5_2_grad" || op == "Pi5_2_grad_box") {
        Arb d1 = op == "Pi5_2_grad" ? Arb::from_double(unhex(a.at("d1").s)) : parse_ball(a.at("d1").s);
        Arb u = op == "Pi5_2_grad" ? Arb::from_double(unhex(a.at("u").s)) : parse_ball(a.at("u").s);
        auto g = d5::Pi5_2_grad_arb_box(d1, Arb::from_double(unhex(a.at("d2").s)), u, R_of(a));
        if (!g) return "none";
        return ball((*g)[0]) + " " + ball((*g)[1]) + " " + ball((*g)[2]);
    }
    if (op == "Pi5_2_lower") return fhex(d5::Pi5_2_lower_corner_f64(unhex(a.at("d1").s), unhex(a.at("d2").s), unhex(a.at("u").s), R_of(a)));
    if (op == "Pi5_2_upper") return fhex(d5::Pi5_2_upper_corner_f64(unhex(a.at("d1").s), unhex(a.at("d2").s), unhex(a.at("u").s), R_of(a)));
    if (op == "G5") return ball(d5::G5_arb(Arb::from_double(unhex(a.at("h").s)), Arb::from_double(unhex(a.at("x").s)), R_of(a)));
    if (op == "pi5_3") {
        const auto& d = a.at("d").arr;
        const auto& u = a.at("u").arr;
        std::optional<double> target;
        if (!a.at("target").is_null()) target = unhex(a.at("target").s);
        Arb R = R_of(a), R2 = d5::frac_to_arb(Q::parse(a.at("R_sq").s));
        return fhex(d5::pi5_3_ub_arb_on_u_box(unhex(d[0].s), unhex(d[1].s), unhex(d[2].s), unhex(u[0].at(0L).s), unhex(u[0].at(1L).s), unhex(u[1].at(0L).s),
                                              unhex(u[1].at(1L).s), unhex(u[2].at(0L).s), unhex(u[2].at(1L).s), R, R2, target));
    }
    if (op == "mvt_upper") {
        std::array<std::pair<Q, Q>, 3> bounds;
        std::array<Arb, 3> grad;
        for (long i = 0; i < 3; i++) {
            bounds[i] = {Q::parse(a.at("bounds").at(i).at(0L).s), Q::parse(a.at("bounds").at(i).at(1L).s)};
            grad[i] = parse_ball(a.at("grad").at(i).s);
        }
        return fhex(d5::mvt_upper(tensor_of(a.at("tensor")), unhex(a.at("err").s), bounds, grad, parse_ball(a.at("center").s)));
    }
    if (op == "cond_D") {
        std::vector<long> rs;
        for (const auto& x : a.at("rs").arr) rs.push_back(x.as_i64());
        return render_stage(d5::verify_condition_D(R_of(a), q_list(a.at("shells")), Q::parse(a.at("d_end").s), rs, matrices(a.at("As")),
                                                    q_list(a.at("z")), q_list(a.at("c"))));
    }
    if (op == "cond_P") {
        std::vector<long> rs;
        for (const auto& x : a.at("rs").arr) rs.push_back(x.as_i64());
        std::vector<py::Poly> H;
        for (const auto& p : a.at("H").arr) H.push_back(q_list(p));
        std::vector<d5::Witness> wit;
        for (const auto& w : a.at("witnesses").arr) wit.push_back({Q::parse(w.at(0L).s), Q::parse(w.at(1L).s), Q::parse(w.at(2L).s)});
        return render_stage(d5::verify_condition_P(R_of(a), q_list(a.at("shells")), Q::parse(a.at("d_end").s), rs, a.at("D").as_i64(), matrices(a.at("As")), H, wit,
                                                    (int)a.at("depth").as_i64()));
    }
    if (op == "radial") {
        const auto& u = a.at("box").arr;
        Arb R2 = d5::frac_to_arb(Q::parse(a.at("R_sq").s));
        bool r = d5::check_radial_pocket_on_u_box(unhex(a.at("poly_ub").s), unhex(a.at("d_lo").s), unhex(a.at("d_hi").s), unhex(u[0].at(0L).s), unhex(u[0].at(1L).s),
                                                   unhex(u[1].at(0L).s), unhex(u[1].at(1L).s), unhex(u[2].at(0L).s), unhex(u[2].at(1L).s), R_of(a), R2,
                                                   a.at("nodes").as_i64());
        return r ? "True" : "False";
    }
    if (op == "legendre" || op == "gegenbauer") {
        auto polys = op == "legendre" ? d5::legendre_polys_rat(a.at("k").as_i64()) : d5::gegenbauer_5d_rat(a.at("D").as_i64());
        std::string s;
        for (size_t i = 0; i < polys.size(); i++) {
            if (i) s += "|";
            for (size_t j = 0; j < polys[i].size(); j++) s += (j ? " " : "") + polys[i][j].str();
        }
        return s;
    }
    if (op == "HB" || op == "RB") {
        long deg = a.at("deg").as_i64();
        py::Block blk;
        for (long k = 0; k <= deg; k++) blk.push_back(d5::parse_sym_matrix(a.at("blk").at(k), deg + 1 - k, "B"));
        if (op == "HB") {
            auto r = d5::build_HB_poly_rat(blk, deg);
            std::string s;
            for (size_t j = 0; j < r.first.size(); j++) s += (j ? " " : "") + r.first[j].str();
            return s + "|" + r.second.str();
        }
        py::QT3 C = d5::build_RB_monomial_3d(blk, deg);
        std::string s;
        for (const auto& q : C.a) s += (s.empty() ? "" : " ") + q.str();
        return s;
    }
    if (op == "parse_rat") return d5::parse_rat(a.at("val"), "name").str();
    if (op == "parse_pos_int") return std::to_string(d5::parse_pos_int(a.at("val"), "name", a.at("zero").b));
    if (op == "ldlt" || op == "parse_sym") {
        Value raw = Value::array();
        for (const auto& row : a.at("M").arr) {
            Value r = Value::array();
            for (const auto& x : row.arr) r.push(x);
            raw.push(r);
        }
        long n = op == "ldlt" ? (long)raw.arr.size() : a.at("n").as_i64();
        py::Matrix M = d5::parse_sym_matrix(raw, op == "ldlt" ? n : (long)raw.arr.size(), "M");
        if (op == "ldlt") {
            d5::exact_ldlt_psd(M, "M");
            return "psd";
        }
        Value out = Value::array();
        for (const auto& row : M) {
            Value r = Value::array();
            for (const auto& x : row) r.push(Value::str(x.str()));
            out.push(r);
        }
        return js::dump(out);
    }
    throw std::runtime_error("unknown op " + op);
}

static void check_bernstein_degree_limits() {
    constexpr long degree = 80;
    auto matrix = d5::power_to_bernstein_matrix_arb(degree, Arb(0L), Arb(1L));
    for (long row = 0; row <= degree; row++) {
        Q expected(1);
        for (long power = 0; power <= degree; power++) {
            const auto& ball = matrix[row][power];
            if (!arb_contains_fmpq(ball.v, expected.v) || (!arb_is_exact(ball.v) && arb_rel_accuracy_bits(ball.v) < 40))
                throw std::runtime_error("incorrect degree-80 Bernstein coefficient at " + std::to_string(row) + "," + std::to_string(power));
            if (power < degree) expected = expected * Q(row - power, degree - power);
        }
    }
    for (long degree_outside : {-1L, degree + 1}) {
        try { d5::power_to_bernstein_matrix_arb(degree_outside, Arb(0L), Arb(1L)); }
        catch (const py::ValueError&) { continue; }
        throw std::runtime_error("unsupported Bernstein degree accepted");
    }
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "usage: d5_unit_test CASES.json\n"; return 2; }
    d5::init_module();
    check_bernstein_degree_limits();
    Value doc = js::parse(util::read_file(argv[1]));
    for (const auto& c : doc.at("cases").arr) {
        std::string op = c.at("op").s, got;
        try {
            got = "ok:" + run_op(op, c.at("args"));
        } catch (const py::Exception& e) {
            got = std::string("error:") + e.type_name() + ":" + e.what();
        }
        checked++;
        per_op[op]++;
        // Documented divergence: parse_pos_int returns a 64-bit integer; beyond that the C++ rejects at once, where
        // Python's value is rejected later by a length or count check of the certificate.
        if (op == "parse_pos_int" && got.rfind("error:OverflowError:int too large for 64-bit arithmetic", 0) == 0 && c.at("args").at("val").is_int()) {
            documented++;
            continue;
        }
        if (got != c.at("want").s) {
            failures++;
            per_op_failed[op]++;
            if (failures <= 25) std::cerr << "MISMATCH " << op << " " << js::dump(c.at("args")).substr(0, 300) << "\n  got  " << got.substr(0, 300) << "\n  want " << c.at("want").s.substr(0, 300) << "\n";
        }
    }
    for (const auto& kv : per_op) std::cout << "  " << kv.first << ": " << kv.second << " cases, " << per_op_failed[kv.first] << " mismatches\n";
    std::cout << "checked " << checked << " cases, " << failures << " mismatches, " << documented << " documented (integer beyond 64 bits)\n";
    if (failures) { std::cout << "D5 UNIT TEST: FAIL\n"; return 1; }
    std::cout << "D5 UNIT TEST: PASS\n";
    return 0;
}
