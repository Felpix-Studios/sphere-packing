// C++ port of verify/D7/test_controls_d7.py. Usage: test_controls_d7 CERT OUT_JSON
//
// CERT must be a certificate that passes. Every mutant below must be rejected. Command-line
// mutants run the whole verifier binary (verify_d7; they fail at parsing, the density check, PSD or
// D, before P and T). The P and T mutants run single components through the same functions the
// verifier uses (d7::run_component), with the mutation applied to the exact data. The Python -O
// control runs the verifier built with NDEBUG (verify_d7_ndebug), which refuses.
// Exit 0 only if every control is rejected and the unmutated certificate's first P and T
// components pass.
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <sstream>
#include <unistd.h>

#include "../common/cli.hpp"
#include "../common/json.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"
#include "d7.hpp"

using py::Arb;
using py::Q;

struct Result {
    std::string control;
    bool rejected;
    std::string message;
};
static std::vector<Result> results;

static std::string make_temp_dir() { return util::make_temp_dir("d7controls."); }

static void remove_tree(const std::string& dir) {
    for (const auto& n : util::list_dir(dir)) util::remove_file(util::join(dir, n));
    rmdir(dir.c_str());
}

static std::string last_line_cut(const std::string& out) {
    std::string s = out;
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' ' || s.back() == '\t')) s.pop_back();
    size_t nl = s.rfind('\n');
    std::string line = nl == std::string::npos ? s : s.substr(nl + 1);
    // Python: (stderr.strip().splitlines() or [""])[-1][:300], in characters; the lines here are ASCII.
    return line.substr(0, 300);
}

// run_cli: write the certificate (an object or the raw text), run the verifier, return (exit code, last line).
static std::pair<int, std::string> run_cli(const js::Value* cert_obj, const std::string* raw, bool opt = false) {
    std::string td = make_temp_dir();
    std::string p = util::join(td, "c.json");
    util::write_file(p, raw ? *raw : js::dump(*cert_obj));
    std::string exe = util::join(cli::bin_dir(), opt ? "verify_d7_ndebug" : "verify_d7");
    std::string output;
    int rc = util::run_capture({exe, p, "--jobs", "1", "--n-pu", "1", "--n-t", "1"}, output);
    remove_tree(td);
    return {rc, last_line_cut(output)};
}

static void expect_reject(const std::string& name, int code, const std::string& msg) {
    bool ok = code != 0;
    results.push_back({name, ok, msg});
    std::cout << (ok ? "PASS " : "FAIL ") << name << ": exit " << code << ": " << msg << std::endl;
}

static std::string unit_component(const js::Value& cert_obj, const d7::Comp& comp, std::string& info, long n_pd = 1, long n_pu = 4, long n_t = 4) {
    std::string td = make_temp_dir();
    std::string p = util::join(td, "c.json");
    util::write_file(p, js::dump(cert_obj));
    std::string status;
    try {
        d7::Context ctx;
        d7::init_context(ctx, p, n_pd, n_pu, n_t);
        try {
            js::Value rec = d7::run_component(ctx, comp);
            status = "PASS";
            info = rec.at("boxes").num;
        } catch (const py::Exception& e) {
            status = "FAIL";
            std::string what = e.what();
            info = std::string(e.type_name()) + ": " + what.substr(0, 200);
        }
    } catch (...) {
        remove_tree(td);
        throw;
    }
    remove_tree(td);
    return status;
}

static std::string comp_label(const d7::Comp& c) { return d7::comp_tuple_repr(c); }

// str(Fraction) of a JSON string value minus/plus a rational
static std::string qstr(const Q& q) { return q.str(); }
static Q jq(const js::Value& v) { return Q::parse(v.as_str()); }

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (argc != 3) throw cli::SystemExit("usage: test_controls_d7 CERT OUT_JSON");
        d7::init_module();
        js::Value base = js::parse(util::read_file(argv[1]));
        std::string out_path = argv[2];

        // command-line mutants
        js::Value m = base;
        {
            Q t = jq(m.at("claimed_U7_bound"));
            Q rsq = jq(m.at("R_sq"));
            Arb R = (Arb::from_fmpz(fmpq_numref(rsq.v)) / Arb::from_fmpz(fmpq_denref(rsq.v))).sqrt();
            auto vol = [](const Arb& r) { return Arb(16L) * py::pow(Arb::pi(), 3L) / Arb(105L) * py::pow(r, 7L); };
            Arb dens = vol(Arb(1L)) / (vol(R) - Arb::from_fmpz(fmpq_numref(t.v)) / Arb::from_fmpz(fmpq_denref(t.v)));
            // below = Fraction(int(float(dens.mid()) * 10 ** 15) - 1, 10 ** 15)
            double scaled = dens.mid().to_double() * 1e15;
            long long n = (long long)std::trunc(scaled) - 1;
            Q below(n, 1000000000000000L);
            m.set("claimed_density_bound", js::Value::str(qstr(below)));
            auto r = run_cli(&m, nullptr);
            expect_reject("claim below Arb enclosure", r.first, r.second);
        }
        m = base;
        m.set("claimed_U7_bound", js::Value::str(qstr(jq(m.at("claimed_U7_bound")) - Q(1L, 1000000000L))));
        {
            auto r = run_cli(&m, nullptr);
            expect_reject("claimed_U7 != t/2", r.first, r.second);
        }
        m = base;
        {
            js::Value& F = m.at("Bs").at(0L).at(0L);
            F.at(0L).at(0L) = js::Value::str(qstr(jq(F.at(0L).at(0L)) - Q(10L)));
            auto r = run_cli(&m, nullptr);
            expect_reject("non-PSD B block", r.first, r.second);
        }
        m = base;
        {
            js::Value& A = m.at("As").at(1L);
            Q a00 = jq(A.at(0L).at(0L));
            Q ab = a00 < Q(0L) ? -a00 : a00;
            A.at(0L).at(0L) = js::Value::str(qstr(-ab - Q(1L)));
            auto r = run_cli(&m, nullptr);
            expect_reject("non-PSD A block", r.first, r.second);
        }
        m = base;
        {
            js::Value& A = m.at("As").at(2L);
            A.at(0L).at(1L) = js::Value::str(qstr(jq(A.at(0L).at(1L)) + Q(1L)));
            auto r = run_cli(&m, nullptr);
            expect_reject("asymmetric A block", r.first, r.second);
        }
        m = base;
        {
            std::string raw = js::dump(m);
            const std::string from = "\"dimension\": 7", to = "\"dimension\": 7.0";
            size_t pos = 0;
            while ((pos = raw.find(from, pos)) != std::string::npos) {
                raw.replace(pos, from.size(), to);
                pos += to.size();
            }
            auto r = run_cli(nullptr, &raw);
            expect_reject("float literal", r.first, r.second);
            std::string raw2 = js::dump(base);
            raw2 = raw2.substr(0, raw2.size() - 1) + ", \"dimension\": 7}";
            r = run_cli(nullptr, &raw2);
            expect_reject("duplicate field", r.first, r.second);
        }
        m = base;
        m.set("dimension", js::Value::integer(6));
        {
            auto r = run_cli(&m, nullptr);
            expect_reject("wrong dimension", r.first, r.second);
        }
        m = base;
        {
            js::Value& sh = m.at("shells");
            sh.at((long)sh.size() - 1) = js::Value::str(qstr(jq(sh.at((long)sh.size() - 2)) + Q(1L, 1000L)));
            auto r = run_cli(&m, nullptr);
            expect_reject("outer shell below triple threshold", r.first, r.second);
        }
        m = base;
        {
            js::Value& F = m.at("Bs").at(-1L).at(0L);
            F.at(0L).at(0L) = js::Value::str(qstr(jq(F.at(0L).at(0L)) + Q(1L, 100000L)));
            auto r = run_cli(&m, nullptr);
            expect_reject("raised c_B (condition D)", r.first, r.second);
        }
        {
            auto r = run_cli(&base, nullptr, true);
            expect_reject("python -O", r.first, r.second);
        }

        // unit-level P and T mutants, and unmutated controls on the same components
        long n_shells = (long)base.at("shells").size();
        d7::Comp compP{'P', {0, 0, 0, 0, 3}};  // rect (0,0), top u-quarter (contains the contact corner u = amax)
        d7::Comp compT{'T', {n_shells - 1, 0, 0, 1}};  // outer shell, a low-u box (zero-overlap region)
        std::string info;
        std::string st = unit_component(base, compP, info);
        results.push_back({"unmutated " + comp_label(compP), st != "PASS", info});
        std::cout << (st == "PASS" ? "PASS" : "FAIL") << " unmutated " << comp_label(compP) << " passes: " << info << std::endl;
        st = unit_component(base, compT, info);
        results.push_back({"unmutated " + comp_label(compT), st != "PASS", info});
        std::cout << (st == "PASS" ? "PASS" : "FAIL") << " unmutated " << comp_label(compT) << " passes: " << info << std::endl;
        m = base;
        {
            js::Value& A1 = m.at("As").at(1L);
            long n = (long)A1.size();
            for (long i = 0; i < n; i++) A1.at(i).at(i) = js::Value::str(qstr(jq(A1.at(i).at(i)) + Q(1L, 100000L)));
            st = unit_component(m, compP, info);
            expect_reject("P: A_1 + 1e-5 I on " + comp_label(compP), st == "PASS" ? 0 : 1, info);
        }
        m = base;
        {
            js::Value& F = m.at("Bs").at(-1L).at(0L);
            F.at(0L).at(0L) = js::Value::str(qstr(jq(F.at(0L).at(0L)) + Q(1L, 1000000L)));
            st = unit_component(m, compT, info);
            expect_reject("T: positive triple polynomial (+1e-6) on " + comp_label(compT), st == "PASS" ? 0 : 1, info);
        }
        bool ok = true;
        for (const auto& r : results) {
            bool unmutated = r.control.rfind("unmutated", 0) == 0;
            if (!unmutated && !r.rejected) ok = false;
            if (unmutated && r.rejected) ok = false;
        }
        js::Value out = js::Value::object();
        out.set("all_controls_behaved", js::Value::boolean(ok));
        js::Value arr = js::Value::array();
        for (const auto& r : results) {
            js::Value o = js::Value::object();
            o.set("control", js::Value::str(r.control));
            o.set("rejected", js::Value::boolean(r.rejected));
            o.set("message", js::Value::str(r.message));
            arr.push(o);
        }
        out.set("results", arr);
        js::DumpOptions d;
        d.indent = 1;
        util::write_file(out_path, js::dump(out, d) + "\n");
        std::cout << (ok ? "ALL CONTROLS BEHAVED" : "SOME CONTROL MISBEHAVED") << std::endl;
        return ok ? 0 : 1;
    });
}
