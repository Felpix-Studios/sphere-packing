// Differential test of the C++ port against frozen results of the Python checkers that earlier versions of the package shipped.
// Reads case files (tests/cases.txt is one),
// calls the C++ function on the same inputs and compares the textual results exactly: binary64 as
// float.hex() (so by bit pattern), rationals as n/d, Arb balls as exact mantissa and exponent of the
// midpoint and of the radius.
// Usage: diff_tests CASES.txt [CASES2.txt ...]
#include <flint/arb.h>
#include <flint/arf.h>
#include <flint/fmpz.h>

#include <cmath>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>

#include "arbx.hpp"
#include "bern.hpp"
#include "exact.hpp"
#include "geom.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "pynum.hpp"
#include "rational.hpp"
#include "typed.hpp"

using py::Arb;
using py::Q;
using Tokens = std::vector<std::string>;

namespace {

std::string hx(double x) { return py::float_hex(x); }
double fl(const std::string& s) { return std::strtod(s.c_str(), nullptr); }
Q qq(const std::string& s) { return Q::parse(s); }

std::string fmpz_str(const fmpz_t z) {
    char* c = fmpz_get_str(nullptr, 10, z);
    std::string s = c;
    flint_free(c);
    return s;
}

std::string qs(const Q& x) { return fmpz_str(fmpq_numref(x.v)) + "/" + fmpz_str(fmpq_denref(x.v)); }

std::string ser(const Arb& x) {
    if (!x.is_finite()) return "nonfinite";
    fmpz_t m, e, rm, re;
    fmpz_init(m); fmpz_init(e); fmpz_init(rm); fmpz_init(re);
    arf_get_fmpz_2exp(m, e, arb_midref(x.v));
    Arb rad = x.rad();
    arf_get_fmpz_2exp(rm, re, arb_midref(rad.v));
    std::string s = fmpz_str(m) + "," + fmpz_str(e) + "," + fmpz_str(rm) + "," + fmpz_str(re);
    fmpz_clear(m); fmpz_clear(e); fmpz_clear(rm); fmpz_clear(re);
    return s;
}

std::vector<double> floats(const Tokens& in, size_t from, size_t count) {
    std::vector<double> v;
    for (size_t i = 0; i < count; i++) v.push_back(fl(in[from + i]));
    return v;
}

Tokens hexes(const std::vector<double>& v) {
    Tokens t;
    for (double x : v) t.push_back(hx(x));
    return t;
}

Tokens qvec(const std::vector<Q>& v) {
    Tokens t;
    for (const Q& x : v) t.push_back(qs(x));
    return t;
}

std::vector<Q> qlist(const Tokens& in, size_t from) {
    std::vector<Q> v;
    for (size_t i = from; i < in.size(); i++) v.push_back(qq(in[i]));
    return v;
}

using Fn = std::function<Tokens(const Tokens&)>;

std::map<std::string, Fn> registry() {
    std::map<std::string, Fn> r;
    namespace G = d4::geom;
    r["geomS"] = [](const Tokens& in) { return Tokens{hx(G::S(fl(in[0])))}; };
    r["geomPi"] = [](const Tokens& in) { return Tokens{hx(G::Pi(fl(in[0]), fl(in[1]), fl(in[2])))}; };
    r["geomAmax"] = [](const Tokens& in) { return Tokens{hx(G::amax(fl(in[0]), fl(in[1])))}; };
    r["osPiFast"] = [](const Tokens& in) { return Tokens{hx(d4::os::Pi_float_fast(fl(in[0]), fl(in[1]), fl(in[2])))}; };
    r["osGradFast"] = [](const Tokens& in) {
        auto g = d4::os::Pi_grad_float_fast(fl(in[0]), fl(in[1]), fl(in[2]));
        return Tokens{hx(g[0]), hx(g[1]), hx(g[2])};
    };
    r["linspace"] = [](const Tokens& in) { return hexes(d4::linspace(fl(in[0]), fl(in[1]), std::stol(in[2]))); };
    r["elev"] = [](const Tokens& in) { return hexes(d4::bern::elevation_matrix(std::stoi(in[0]), std::stoi(in[1]))); };
    r["split"] = [](const Tokens& in) {
        bool rig = in[0] == "1";
        size_t N = (size_t)std::stol(in[1]);
        std::array<int, 3> dims = {std::stoi(in[2]), std::stoi(in[3]), std::stoi(in[4])};
        int ax = std::stoi(in[5]);
        std::vector<double> B = floats(in, 6, in.size() - 6), L, R;
        d4::bern::split(B, N, dims, ax, rig, L, R, false);
        Tokens t = hexes(L);
        t.push_back("|");
        for (const std::string& s : hexes(R)) t.push_back(s);
        return t;
    };
    r["detbern"] = [](const Tokens& in) {
        bool rig = in[0] == "1";
        size_t N = (size_t)std::stol(in[1]);
        int n = std::stoi(in[2]);
        std::vector<double> lo = floats(in, 3, 3 * N), hi = floats(in, 3 + 3 * N, 3 * N);
        return hexes(d4::bern::det_bern(lo, hi, N, n, rig));
    };
    r["boxb"] = [](const Tokens& in) {
        size_t N = (size_t)std::stol(in[0]);
        int n = std::stoi(in[1]);
        double thr = fl(in[2]), scale = fl(in[3]);
        std::vector<double> lo = floats(in, 4, 3 * N), hi = floats(in, 4 + 3 * N, 3 * N);
        size_t S = (size_t)(n + 1) * (size_t)(n + 1) * (size_t)(n + 1);
        std::vector<double> B = floats(in, 4 + 6 * N, N * S);
        try {
            d4::bern::ErrstateRaise guard;
            auto bb = d4::bern::box_bounds(lo, hi, B, N, n, true, thr, 24, scale);
            std::string feas;
            for (char f : bb.feas) feas += f ? '1' : '0';
            Tokens t{feas};
            for (const std::string& s : hexes(bb.ub)) t.push_back(s);
            t.push_back("|");
            for (const std::string& s : hexes(bb.dmin)) t.push_back(s);
            return t;
        } catch (const py::FloatingPointError&) {
            return Tokens{"FPE"};
        }
    };
    r["mids"] = [](const Tokens& in) {
        std::vector<double> lo{fl(in[0])}, hi{fl(in[1])}, half;
        if (!d4::bern::exact_midpoints(lo, hi, half)) return Tokens{"None"};
        return Tokens{hx(half[0])};
    };
    r["checkup"] = [](const Tokens& in) {
        int n = std::stoi(in[0]);
        std::string sym = in[1] == "none" ? "" : in[1];
        double target = fl(in[2]);
        std::array<std::array<double, 2>, 3> box = {{{fl(in[3]), fl(in[4])}, {fl(in[5]), fl(in[6])}, {fl(in[7]), fl(in[8])}}};
        size_t side = (size_t)n + 1;
        std::vector<double> B = floats(in, 9, side * side * side);
        auto res = d4::bern::check_upper(B, {(long)side, (long)side, (long)side}, box, target, sym, 3000);
        std::string why;
        for (char c : res.reason) why += (c == ' ' ? '_' : c);
        return Tokens{res.ok ? "1" : "0", std::to_string(res.nboxes), why.empty() ? "-" : why};
    };
    r["legendre"] = [](const Tokens& in) { return qvec(d4::exact::legendre_mono(std::stoi(in[0]))); };
    r["gegen"] = [](const Tokens& in) {
        int k = std::stoi(in[0]);
        return qvec(k ? d4::exact::gegen_mono(k) : std::vector<Q>{Q(1)});
    };
    r["cheb"] = [](const Tokens& in) {
        Tokens t;
        for (const auto& row : d4::exact::cheb_mono(std::stoi(in[0])))
            for (long x : row) t.push_back(std::to_string(x));
        return t;
    };
    r["bern1d"] = [](const Tokens& in) { return qvec(d4::exact::bern_coeffs_1d(qlist(in, 2), qq(in[0]), qq(in[1]))); };
    r["exS"] = [](const Tokens& in) {
        Arb b = d4::exact::S_arb(qq(in[0]));
        return Tokens{ser(b), qs(d4::exact::lower(b)), qs(d4::exact::upper(b))};
    };
    r["osS"] = [](const Tokens& in) {
        Arb b = d4::os::S_arb(qq(in[0]));
        return Tokens{ser(b), hx(d4::os::arb_lower_float(b)), qs(d4::os::arb_upper_fr(b))};
    };
    r["exPi"] = [](const Tokens& in) {
        try {
            return Tokens{ser(d4::exact::Pi_arb(qq(in[0]), qq(in[1]), qq(in[2])))};
        } catch (const py::ValueError&) {
            return Tokens{"ValueError"};
        }
    };
    r["osPi"] = [](const Tokens& in) {
        Arb v = d4::os::Pi_arb(qq(in[0]), qq(in[1]), qq(in[2]));
        return Tokens{ser(v), hx(d4::os::arb_lower_float(v))};
    };
    r["osGrad"] = [](const Tokens& in) {
        auto gb = d4::os::Pi_grad_bounds_arb(qq(in[0]), qq(in[1]), qq(in[2]), qq(in[3]), qq(in[4]), qq(in[5]));
        if (!gb) return Tokens{"None"};
        return Tokens{ser((*gb)[0]), ser((*gb)[1]), ser((*gb)[2]), ser((*gb)[3])};
    };
    r["floatUp"] = [](const Tokens& in) { return Tokens{hx(d4::typed::float_up(qq(in[0])))}; };
    r["floatDown"] = [](const Tokens& in) { return Tokens{hx(d4::typed::float_down(qq(in[0])))}; };
    r["tvar"] = [](const Tokens& in) { return Tokens{qs(d4::typed::tvar(Q(2), Q(5, 2), qq(in[0])))}; };
    r["tau"] = [](const Tokens& in) { return Tokens{qs(d4::typed::tau(qq(in[0]), qq(in[1])))}; };
    r["piLower"] = [](const Tokens& in) { return Tokens{hx(d4::typed::pi_lower_float(qq(in[0]), qq(in[1]), qq(in[2])))}; };
    r["chebT"] = [](const Tokens& in) {
        Tokens t;
        for (const auto& p : d4::os::cheb_T_series(qq(in[1]), qq(in[2]), std::stoi(in[0]))) {
            for (const Q& c : p) t.push_back(qs(c));
            t.push_back("1000000000/1");
        }
        return t;
    };
    r["gegG"] = [](const Tokens& in) {
        Tokens t;
        for (const auto& p : d4::os::gegen_G_series(qq(in[1]), qq(in[2]), std::stoi(in[0]))) {
            for (const Q& c : p) t.push_back(qs(c));
            t.push_back("1000000000/1");
        }
        return t;
    };
    r["p2b"] = [](const Tokens& in) { return qvec(d4::os::power_to_bernstein(qlist(in, 1), std::stoi(in[0]))); };
    r["reparam"] = [](const Tokens& in) { return qvec(d4::os::poly_reparam_bernstein(qlist(in, 2), qq(in[0]), qq(in[1]))); };
    r["ldl"] = [](const Tokens& in) {
        size_t m = (size_t)std::stol(in[0]);
        d4::os::Matrix M(m, std::vector<Q>(m));
        for (size_t i = 0; i < m; i++)
            for (size_t j = 0; j < m; j++) M[i][j] = qq(in[1 + i * m + j]);
        auto res = d4::os::ldl_psd_exact(M);
        Tokens t{res.first ? "1" : "0"};
        for (const Q& p : res.second) t.push_back(qs(p));
        return t;
    };
    return r;
}

}  // namespace

int main(int argc, char** argv) {
    py::ctx.prec = 200;
    d4::require_ieee_environment();
    auto reg = registry();
    std::map<std::string, std::pair<long, long>> counts;     // kind -> (pass, fail)
    long shown = 0;
    for (int a = 1; a < argc; a++) {
        std::ifstream in(argv[a]);
        std::string line;
        long lineno = 0;
        while (std::getline(in, line)) {
            lineno++;
            std::istringstream ss(line);
            Tokens all;
            std::string tok;
            while (ss >> tok) all.push_back(tok);
            size_t arrow = 0;
            while (arrow < all.size() && all[arrow] != "=>") arrow++;
            std::string kind = all[0];
            Tokens ins(all.begin() + 1, all.begin() + (long)arrow), want(all.begin() + (long)arrow + 1, all.end());
            auto it = reg.find(kind);
            if (it == reg.end()) { std::cout << "unknown kind " << kind << std::endl; return 2; }
            Tokens got;
            try {
                got = it->second(ins);
            } catch (const std::exception& e) {
                got = Tokens{std::string("EXC:") + e.what()};
            }
            if (got == want) counts[kind].first++;
            else {
                counts[kind].second++;
                if (shown++ < 12) {
                    std::cout << "MISMATCH " << argv[a] << ":" << lineno << " " << kind << "\n  inputs:";
                    for (size_t i = 0; i < ins.size() && i < 12; i++) std::cout << " " << ins[i];
                    std::cout << "\n  python:";
                    for (size_t i = 0; i < want.size() && i < 6; i++) std::cout << " " << want[i];
                    std::cout << "\n  c++   :";
                    for (size_t i = 0; i < got.size() && i < 6; i++) std::cout << " " << got[i];
                    std::cout << std::endl;
                }
            }
        }
    }
    long pass = 0, fail = 0;
    for (const auto& kv : counts) {
        std::cout << "  " << kv.first << ": " << kv.second.first << " equal, " << kv.second.second << " different" << std::endl;
        pass += kv.second.first;
        fail += kv.second.second;
    }
    std::cout << (fail == 0 ? "DIFF TESTS PASS: " : "DIFF TESTS FAIL: ") << pass << " equal, " << fail << " different" << std::endl;
    return fail == 0 ? 0 : 1;
}
