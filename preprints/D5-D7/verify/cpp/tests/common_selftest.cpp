// Differential test of verify/cpp/common against Python 3.14 and python-flint 0.9.0.
// Usage: common_selftest CASES.json   (tests/data/common_cases.json, recorded from those programs)
// Exits 0 and prints COMMON SELFTEST: PASS only if every case matches exactly.
#include <cstdio>
#include <cstring>
#include <functional>
#include <iostream>

#include "../common/arbx.hpp"
#include "../common/json.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/pynp.hpp"
#include "../common/rational.hpp"
#include "../common/util.hpp"

using namespace py;

static long failures = 0, checked = 0;

static void expect(const std::string& what, const std::string& got, const std::string& want) {
    checked++;
    if (got != want) {
        failures++;
        if (failures <= 40) std::cerr << "MISMATCH " << what << "\n  got  " << got << "\n  want " << want << "\n";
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
    } catch (const py::ValueError&) {
        return "error:ValueError";  // also JSONDecodeError and UnicodeDecodeError, as the recording script maps them
    } catch (const py::Exception& e) {
        return std::string("error:") + e.type_name();
    }
}

static std::string ball(const Arb& x) {
    if (!x.is_finite()) return "nonfinite:" + x.str();
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    arf_get_fmpz_2exp(m, e, arb_midref(x.v));
    std::string s = std::string(fmpz_get_str(nullptr, 10, m)) + "p" + fmpz_get_str(nullptr, 10, e);
    arf_t r;
    arf_init(r);
    arf_set_mag(r, arb_radref(x.v));
    arf_get_fmpz_2exp(m, e, r);
    s += std::string("r") + fmpz_get_str(nullptr, 10, m) + "p" + fmpz_get_str(nullptr, 10, e);
    arf_clear(r);
    fmpz_clear(m); fmpz_clear(e);
    return s;
}

// Python's type(e).__name__ for the exception classes the JSON layer raises.
static std::string short_type(const py::Exception& e) {
    std::string t = e.type_name();
    size_t k = t.rfind('.');
    return k == std::string::npos ? t : t.substr(k + 1);
}

// "ok:<json.dumps>" or "error:<class>:<message>", as the recording script builds it.
static std::string loads_outcome(const std::function<js::Value()>& f) {
    try {
        return "ok:" + js::dump(f());
    } catch (const py::Exception& e) {
        return "error:" + short_type(e) + ":" + e.what();
    }
}

static std::string unhex_bytes(const std::string& h) {
    std::string out;
    for (size_t i = 0; i + 1 < h.size(); i += 2) out.push_back((char)std::stoi(h.substr(i, 2), nullptr, 16));
    return out;
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "usage: common_selftest CASES.json\n"; return 2; }
    js::Value cases = js::parse(util::read_file(argv[1]));

    for (const auto& row : cases.at("float").arr) {
        double x = unhex(row.at("x").as_str()), y = unhex(row.at("y").as_str());
        std::string tag = "float " + row.at("x").as_str();
        expect(tag + " repr", float_repr(x), row.at("repr").as_str());
        expect(tag + " hex", float_hex(x), row.at("hex").as_str());
        expect(tag + " e3", format_e(x, 3), row.at("e3").as_str());
        expect(tag + " f6", format_f(x, 6), row.at("f6").as_str());
        expect(tag + " ulp", fhex(py::ulp(x)), row.at("ulp").as_str());
        expect(tag + " next_up", fhex(py::nextafter(x, INFINITY)), row.at("next_up").as_str());
        expect(tag + " next_toward", fhex(py::nextafter(x, y)), row.at("next_toward_y").as_str());
        expect(tag + " div", guarded([&] { return fhex(py::div(x, y)); }), row.at("div").as_str());
        std::string want_pow = row.at("pow").as_str();
        std::string got_pow = guarded([&] { return fhex(py::pow(x, y)); });
        if (want_pow == "complex") want_pow = "error:ValueError";  // documented divergence: CPython returns complex
        // Negative base, finite non-integer exponent: CPython goes to complex arithmetic
        // (a complex result or a complex OverflowError); the port raises ValueError.
        if (x < 0 && std::isfinite(y) && y != std::floor(y) && std::isfinite(x)) want_pow = "error:ValueError";
        expect(tag + " pow", got_pow, want_pow);
        expect(tag + " sqrt", guarded([&] { return fhex(py::sqrt(x)); }), row.at("sqrt").as_str());
    }

    for (const auto& row : cases.at("fsum").arr) {
        std::vector<double> v;
        for (const auto& h : row.at("values").arr) v.push_back(unhex(h.as_str()));
        expect("fsum", guarded([&] { return fhex(py::fsum(v)); }), row.at("fsum").as_str());
    }

    for (const auto& row : cases.at("fraction").arr) {
        if (row.contains("text")) {
            std::string t = row.at("text").as_str();
            std::string got = guarded([&] { return Q::parse(t).str(); });
            expect("Fraction('" + t + "')", got, row.at("str").as_str());
            if (row.contains("float") && got.rfind("error:", 0) != 0)
                expect("float(Fraction('" + t + "'))", guarded([&] { return fhex(Q::parse(t).to_double()); }), row.at("float").as_str());
        } else {
            double x = unhex(row.at("double").as_str());
            std::string got = guarded([&] { return Q::from_double(x).str(); });
            expect("Fraction(" + row.at("double").as_str() + ")", got, row.at("str").as_str());
            if (row.contains("back")) expect("back", fhex(Q::from_double(x).to_double()), row.at("back").as_str());
        }
    }

    for (const auto& prog : cases.at("arb").arr) {
        ctx.prec = prog.at("prec").as_i64();
        std::vector<Arb> vals;
        for (const auto& op : prog.at("program").arr) {
            std::string name = op.at(0).as_str();
            if (name == "frac") vals.push_back(Arb::frac(Q::parse(op.at(1).as_str())));
            else if (name == "d") vals.push_back(Arb::from_double(unhex(op.at(1).as_str())));
            else if (name == "int") vals.push_back(Arb((long)op.at(1).as_i64()));
            else if (name == "pi") vals.push_back(Arb::pi());
            else if (name == "fmpq") vals.push_back(Arb::from_fmpq(Q::parse(op.at(1).as_str())));
            else {
                const Arb a = vals[op.at(1).as_i64()];
                if (name == "neg") vals.push_back(-a);
                else if (name == "abs") vals.push_back(abs(a));
                else if (name == "sqrt") vals.push_back(a.sqrt());
                else if (name == "acos") vals.push_back(a.acos());
                else if (name == "cos") vals.push_back(a.cos());
                else if (name == "sin") vals.push_back(a.sin());
                else if (name == "upper") vals.push_back(a.upper());
                else if (name == "lower") vals.push_back(a.lower());
                else if (name == "mid") vals.push_back(a.mid());
                else if (name == "rad") vals.push_back(a.rad());
                else if (op.size() == 3) {
                    const Arb b = vals[op.at(2).as_i64()];
                    if (name == "add") vals.push_back(a + b);
                    else if (name == "sub") vals.push_back(a - b);
                    else if (name == "mul") vals.push_back(a * b);
                    else if (name == "div") vals.push_back(a / b);
                    else if (name == "pow") vals.push_back(pow(a, b));
                    else if (name == "atan2") vals.push_back(Arb::atan2(a, b));
                    else if (name == "union") vals.push_back(a.union_(b));
                    else { std::cerr << "unknown op " << name << "\n"; return 2; }
                } else {
                    long k = op.at(2).as_i64();
                    double f = unhex(op.at(3).as_str());
                    if (name == "add_int") vals.push_back(a + k);
                    else if (name == "sub_int") vals.push_back(a - k);
                    else if (name == "mul_int") vals.push_back(a * k);
                    else if (name == "div_int") vals.push_back(a / k);
                    else if (name == "int_add") vals.push_back(k + a);
                    else if (name == "int_sub") vals.push_back(k - a);
                    else if (name == "int_mul") vals.push_back(k * a);
                    else if (name == "int_div") vals.push_back(k / a);
                    else if (name == "powi") vals.push_back(pow(a, k));
                    else if (name == "add_float") vals.push_back(a + f);
                    else if (name == "mul_float") vals.push_back(a * f);
                    else if (name == "float_sub") vals.push_back(f - a);
                    else if (name == "float_div") vals.push_back(f / a);
                    else { std::cerr << "unknown op " << name << "\n"; return 2; }
                }
            }
        }
        const auto& want = prog.at("expect").arr;
        for (size_t i = 0; i < vals.size(); i++) {
            const Arb& v = vals[i];
            const Arb& o = vals[(i * 7 + 3) % vals.size()];
            std::string tag = "arb[" + std::to_string(i) + "] " + js::dump(prog.at("program").at((long)i));
            expect(tag + " ball", ball(v), want[i].at("ball").as_str());
            expect(tag + " float", fhex(v.to_double()), want[i].at("float").as_str());
            expect(tag + " str", v.str(), want[i].at("str").as_str());
            bool c[9] = {v < o, v <= o, v > o, v >= o, v == o, v != o, v < 0L, v > 1L, 2L < v};
            for (int k = 0; k < 9; k++)
                expect(tag + " cmp" + std::to_string(k), c[k] ? "1" : "0", want[i].at("cmp").at(k).b ? "1" : "0");
        }
    }

    for (const auto& row : cases.at("json").arr) {
        std::string t = row.at("text").as_str();
        std::string got = guarded([&] { return js::dump(js::parse(t)); });
        expect("json " + t, got, row.at("dump").as_str());
        if (row.contains("dump_indent_sorted")) {
            js::DumpOptions a; a.indent = 2; a.sort_keys = true;
            js::DumpOptions b; b.compact = true; b.sort_keys = true;
            expect("json indent " + t, js::dump(js::parse(t), a), row.at("dump_indent_sorted").as_str());
            expect("json compact " + t, js::dump(js::parse(t), b), row.at("dump_compact_sorted").as_str());
        }
    }
    for (const auto& row : cases.at("json_errors").arr) {
        std::string t = row.at("text").as_str();
        expect("json_errors " + js::py_repr_str(t), loads_outcome([&] { return js::parse(t); }), row.at("want").as_str());
    }

    // str semantics: read_text() then json.loads(str). bytes semantics: json.loads(bytes).
    for (const auto& row : cases.at("utf8").arr) {
        std::string b = unhex_bytes(row.at("hex").as_str());
        std::string strict;
        try {
            strict = "ok:ok:" + js::dump(js::parse(b));
        } catch (const py::UnicodeDecodeError& e) {
            strict = std::string("error:") + short_type(e) + ":" + e.what();
        } catch (const py::Exception& e) {
            strict = "ok:error:" + short_type(e) + ":" + e.what();
        }
        expect("utf8 strict " + row.at("hex").as_str(), strict, row.at("strict").as_str());
        expect("utf8 bytes " + row.at("hex").as_str(), loads_outcome([&] { return js::parse_bytes(b); }), row.at("bytes").as_str());
    }

    for (const auto& row : cases.at("repr").arr)
        expect("py_repr " + row.at("text").as_str(), js::py_repr(js::parse(row.at("text").as_str())), row.at("repr").as_str());

    for (const auto& row : cases.at("np").at("sum").arr) {
        std::vector<double> v;
        for (const auto& h : row.at("values").arr) v.push_back(unhex(h.as_str()));
        expect("np.sum n=" + std::to_string(v.size()), fhex(pynp::sum(v)), row.at("sum").as_str());
    }
    for (const auto& row : cases.at("np").at("linspace").arr) {
        std::vector<double> got = pynp::linspace(unhex(row.at("start").as_str()), unhex(row.at("stop").as_str()), row.at("num").as_i64());
        const auto& want = row.at("values").arr;
        expect("np.linspace length", std::to_string(got.size()), std::to_string(want.size()));
        for (size_t i = 0; i < got.size() && i < want.size(); i++)
            expect("np.linspace " + row.at("start").as_str() + " " + row.at("stop").as_str() + " [" + std::to_string(i) + "]", fhex(got[i]), want[i].as_str());
    }

    // SHA-256 known answers
    expect("sha256 empty", util::sha256_hex(""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    expect("sha256 abc", util::sha256_hex("abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    std::string million(1000000, 'a');
    expect("sha256 million a", util::sha256_hex(million), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");

    std::cout << "checked " << checked << " values, " << failures << " mismatches\n";
    if (failures) { std::cout << "COMMON SELFTEST: FAIL\n"; return 1; }
    std::cout << "COMMON SELFTEST: PASS\n";
    return 0;
}
