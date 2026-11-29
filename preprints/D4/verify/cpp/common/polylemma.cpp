#include "polylemma.hpp"

#include <dlfcn.h>
#include <unistd.h>

#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>

#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "source_hashes.hpp"
#include "util.hpp"

namespace polylemma {

const char* VERSION = "fresh-outward-polynomial-cap-v1";
const char* EXPECTED_CORE = "8375eec14772e5ab47e57f01b69ca7c132900d35c95884a5bcec13811578ecc3";

namespace {

extern "C" {
typedef int (*ArbPocketCallback)(double, double, double, double, double, double, double, int);
struct VerifyTResult {  // layout of the struct in polynomial_core.cpp
    int passed;
    int fail_code;
    int64_t boxes;
    int64_t active_checks;
    int64_t arb_fallbacks;
    int64_t clipped_count;
    double max_zero_region_ub;
    double fail_a0, fail_a1, fail_b0, fail_b1, fail_c0, fail_c1, fail_val;
};
typedef int (*CheckEnvFn)();
typedef void (*VerifyShellFn)(int, int, const double*, double, const double*, double, double, double, double, double, double, double, double,
                              double, int, ArbPocketCallback, VerifyTResult*);
}

struct Library {
    bool loaded = false;
    void* handle = nullptr;
    CheckEnvFn check_ieee_env = nullptr;
    VerifyShellFn verify_shell = nullptr;
    js::Value compile;
    std::string tempdir;
};
std::map<long, Library> g_libs;
std::map<long, std::map<std::string, js::Value>> g_proved;

const std::vector<std::string>& compiler_arguments() {
    static const std::vector<std::string> a = {"-O3", "-std=c++17", "-ffp-contract=off", "-fno-fast-math", "-shared", "-fPIC"};
    return a;
}

std::string package_root_impl() {
    // bin/ is verify/cpp/bin, so the package root is three levels up.
    return util::resolve(util::join(util::self_exe_dir(), "../../.."));
}

void library(long dim) {
    Library& g_lib = g_libs[dim];
    std::string source = core_path(dim);
    py::require(util::sha256_file(source) == EXPECTED_CORE, "polynomial core identity mismatch");
    if (g_lib.loaded) return;
    // The core is compiled into a new directory under $TMPDIR (else /tmp) and loaded from there, so
    // that directory must be writable and must allow executable files (no noexec mount).
    try {
        g_lib.tempdir = util::make_temp_dir("outward_poly_core_");
    } catch (const py::Exception& e) {
        throw py::AssertionError(std::string("Polynomial core compilation failed: no temporary directory: ") + e.what());
    }
    std::string binary = g_lib.tempdir + "/core.so";
    std::vector<std::string> command = {core_compiler()};
    for (const auto& a : compiler_arguments()) command.push_back(a);
    command.push_back(source);
    command.push_back("-o");
    command.push_back(binary);
    std::string output;
    int rc = util::run_capture(command, output);
    py::require(rc == 0, "Polynomial core compilation failed: " + output);
    g_lib.handle = ::dlopen(binary.c_str(), RTLD_NOW | RTLD_LOCAL);
    if (g_lib.handle == nullptr) {
        const char* why = ::dlerror();
        throw py::AssertionError(std::string("Polynomial core load failed: ") + (why ? why : "unknown"));
    }
    g_lib.check_ieee_env = (CheckEnvFn)::dlsym(g_lib.handle, "check_ieee_env");
    g_lib.verify_shell = (VerifyShellFn)::dlsym(g_lib.handle, "verify_condition_T_shell_cpp");
    py::require(g_lib.check_ieee_env && g_lib.verify_shell, "Polynomial core symbols missing");
    py::require(g_lib.check_ieee_env() == 1, "Strict binary64 environment rejected");
    js::Value c = js::Value::object();
    c.set("source_sha256", js::Value::str(EXPECTED_CORE));
    c.set("binary_sha256", js::Value::str(util::sha256_file(binary)));
    js::Value args = js::Value::array();
    for (const auto& a : compiler_arguments()) args.push(js::Value::str(a));
    c.set("compiler_arguments", args);
    c.set("fresh_compile", js::Value::boolean(true));
    c.set("IEEE754_environment_pass", js::Value::boolean(true));
    g_lib.compile = c;
    g_lib.loaded = true;
}

js::Value rational_tree(const std::vector<Block>& Bs) {
    js::Value out = js::Value::array();
    for (const auto& blk : Bs) {
        js::Value b = js::Value::array();
        for (const auto& m : blk) {
            js::Value mm = js::Value::array();
            for (const auto& row : m) {
                js::Value r = js::Value::array();
                for (const auto& x : row) r.push(js::Value::str(x.str()));
                mm.push(r);
            }
            b.push(mm);
        }
        out.push(b);
    }
    return out;
}

}  // namespace

// Compiler for the pinned core: the program named by $CXX if set, else the one that built the checkers
// (the build script writes it to the generated header). One program name or path, no arguments.
std::string core_compiler() {
    const char* env = ::getenv("CXX");
    if (env != nullptr && *env != '\0') return env;
    return buildinfo::CXX;
}

std::string core_path(long dim) { return util::join(package_root_impl(), "verify/D" + std::to_string(dim) + "/polynomial_core.cpp"); }
std::string package_root() { return package_root_impl(); }

std::string helper_sha256_on_disk() { return util::sha256_file(util::join(package_root_impl(), "verify/cpp/common/polylemma.cpp")); }
const char* helper_sha256_pinned() { return srchash::COMMON_POLYLEMMA_CPP; }

bool built_with_ndebug() {
#ifdef NDEBUG
    return true;
#else
    return false;
#endif
}

std::string exact_input_digest(long dim, const std::vector<Q>& shells, const std::vector<long>& degs, const std::vector<Block>& Bs) {
    js::Value data = js::Value::object();
    data.set("dimension", js::Value::integer(dim));
    js::Value sh = js::Value::array();
    for (const auto& s : shells) sh.push(js::Value::str(s.str()));
    data.set("shells", sh);
    js::Value dg = js::Value::array();
    for (long d : degs) dg.push(js::Value::integer(d));
    data.set("degs", dg);
    data.set("Bs", rational_tree(Bs));
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    return util::sha256_hex(js::dump(data, o));
}

const js::Value* proved(long dim, const std::string& digest) {
    auto& reg = g_proved[dim];
    auto it = reg.find(digest);
    return it == reg.end() ? nullptr : &it->second;
}

js::Value prove(const Namespace& V, long dim, const Arb& /*R*/, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs,
                const std::vector<Block>& Bs) {
    // normalized()
    py::require(dim == 5 || dim == 6);
    py::require(shells.size() == degs.size() && degs.size() == Bs.size() && !shells.empty());
    for (long d : degs) py::require(0 <= d && d <= 28);
    for (const auto& s : shells) py::require(s > Q(2L) && s * s < Q(8L));
    for (size_t i = 0; i + 1 < shells.size(); i++) py::require(shells[i] < shells[i + 1]);
    std::string digest = exact_input_digest(dim, shells, degs, Bs);
    library(dim);
    Library& g_lib = g_libs[dim];
    if (const js::Value* p = proved(dim, digest)) return js::parse(js::dump(*p));
    double started = util::now();
    py::require(py::ctx.prec >= 200);
    std::vector<QT3> tensors;
    for (size_t j = 0; j < shells.size(); j++) tensors.push_back(V.build_RB_monomial_3d(Bs[j], degs[j]));
    QT3 gram(3, 3, 3);
    gram(0, 0, 0) = Q(1L);
    gram(2, 0, 0) = Q(-1L);
    gram(0, 2, 0) = Q(-1L);
    gram(0, 0, 2) = Q(-1L);
    gram(1, 1, 1) = Q(2L);
    js::Value stats = js::Value::array();
    long total = 0;
    for (size_t j = 0; j < shells.size(); j++) {
        const Q& shell = shells[j];
        long degree = 0;
        for (size_t k = j; k < degs.size(); k++) degree = std::max(degree, degs[k]);
        QT3 coeff(degree + 1, degree + 1, degree + 1);
        for (size_t k = j; k < shells.size(); k++)
            for (long a = 0; a <= degs[k]; a++)
                for (long b = 0; b <= degs[k]; b++)
                    for (long c = 0; c <= degs[k]; c++) coeff(a, b, c) += tensors[k](a, b, c);
        Q maximum = Q(1L) - Q(2L) / shell.pow(2);
        double hi = dim == 6 ? V.fraction_upper_f64(maximum) : V.arb_upper_f64(V.frac_to_arb(maximum));
        Q exact_hi = Q::from_double(hi);
        py::require(maximum <= exact_hi && exact_hi < Q(1L));
        auto [B, err] = V.convert(coeff, Q(-1L), exact_hi, Q(-1L), exact_hi, Q(-1L), exact_hi);
        auto [G, gerr] = V.convert(gram, Q(-1L), exact_hi, Q(-1L), exact_hi, Q(-1L), exact_hi);
        py::require(B.n[0] == degree + 1 && B.n[1] == degree + 1 && B.n[2] == degree + 1 && G.n[0] == 3 && G.n[1] == 3 && G.n[2] == 3);
        for (double x : B.a) py::require(std::isfinite(x));
        for (double x : G.a) py::require(std::isfinite(x));
        py::require(std::isfinite(err) && err >= 0 && std::isfinite(gerr) && gerr >= 0);
        VerifyTResult result;
        std::memset(&result, 0, sizeof result);
        g_lib.verify_shell((int)dim, (int)degree, B.a.data(), err, G.a.data(), gerr, hi,
                           V.arb_lower_f64(V.frac_to_arb(j == 0 ? Q(2L) : shells[j - 1])), V.arb_upper_f64(V.frac_to_arb(shell)),
                           V.arb_lower_f64(R_sq), V.arb_upper_f64(R_sq), V.arb_upper_f64(Arb::pi()), 1.0, 0.0, 60, nullptr, &result);
        py::require(result.passed == 1 && result.fail_code == 0,
                    "Polynomial nonpositivity rejected shell" + std::to_string(j) + ": code" + std::to_string(result.fail_code) + ", value" +
                        py::float_repr(result.fail_val));
        py::require(result.boxes > 0 && result.active_checks == 0 && result.arb_fallbacks == 0);
        py::require(std::isfinite(result.max_zero_region_ub) && result.max_zero_region_ub <= 0);
        js::Value s = js::Value::object();
        s.set("shell_index", js::Value::integer((long)j));
        s.set("umax", js::Value::str(maximum.str()));
        s.set("root_upper_binary64", js::Value::str(py::float_hex(hi)));
        s.set("boxes", js::Value::integer(result.boxes));
        s.set("active_geometry_checks", js::Value::integer(0));
        s.set("Arb_callbacks", js::Value::integer(0));
        s.set("maximum_polynomial_upper_bound", js::Value::real(result.max_zero_region_ub));
        s.set("PSD_clippings", js::Value::integer(result.clipped_count));
        s.set("root_B_bytes_sha256", js::Value::str(util::sha256_hex(B.bytes())));
        s.set("root_error_binary64", js::Value::str(py::float_hex(err)));
        stats.push(s);
        total += result.boxes;
    }
    js::Value record = js::Value::object();
    record.set("status", js::Value::str("COMPLETE_OUTWARD_POLYNOMIAL_NONPOSITIVITY_PASS"));
    record.set("scope", js::Value::str("Tail B polynomials on every sorted PSD angular domain; positive overlap still requires canonical proof"));
    record.set("version", js::Value::str(VERSION));
    record.set("dimension", js::Value::integer(dim));
    record.set("exact_polynomial_input_sha256", js::Value::str(digest));
    record.set("helper_sha256", js::Value::str(helper_sha256_on_disk()));
    record.set("Cplusplus_core_sha256", js::Value::str(EXPECTED_CORE));
    record.set("compile_and_environment", g_lib.compile);
    record.set("shells", stats);
    record.set("total_boxes", js::Value::integer(total));
    record.set("elapsed_seconds", js::Value::real(util::now() - started));
    record.set("positive_overlap_T_proved", js::Value::boolean(false));
    g_proved[dim][digest] = record;
    return js::parse(js::dump(record));
}

namespace {
[[noreturn]] void guard_fail(const std::string& reason) {
    throw py::ValueError("Condition (T_polynomial) FAILED: lemma guard: " + reason);
}
bool same_typed(const js::Value& a, const js::Value& b) { return a.k == b.k && js::equal(a, b); }
}  // namespace

js::Value require_lemma(const js::Value& lemma, long dim, const std::vector<Q>& shells, const std::vector<long>& degs,
                        const std::vector<Block>& Bs, bool optimized) {
    // Python: `if sys.flags.optimize or not __debug__`. The C++ analog of -O is a build with
    // NDEBUG, and the guard controls' -O probe sets `optimized`.
    if (optimized || built_with_ndebug()) guard_fail("Python -O strips the lemma's own assertions (C++: NDEBUG build or stripped-check probe)");
    if (helper_sha256_on_disk() != helper_sha256_pinned()) guard_fail("polynomial helper module missing or changed");
    if (util::sha256_file(core_path(dim)) != std::string(EXPECTED_CORE)) guard_fail("C++ core changed");
    std::string digest = exact_input_digest(dim, shells, degs, Bs);
    if (!lemma.is_object()) guard_fail("no lemma record");
    js::Value expected = js::Value::object();
    expected.set("status", js::Value::str("COMPLETE_OUTWARD_POLYNOMIAL_NONPOSITIVITY_PASS"));
    expected.set("version", js::Value::str(VERSION));
    expected.set("dimension", js::Value::integer(dim));
    expected.set("exact_polynomial_input_sha256", js::Value::str(digest));
    expected.set("helper_sha256", js::Value::str(helper_sha256_pinned()));
    expected.set("Cplusplus_core_sha256", js::Value::str(EXPECTED_CORE));
    expected.set("positive_overlap_T_proved", js::Value::boolean(false));
    for (size_t i = 0; i < expected.keys.size(); i++) {
        const js::Value* got = lemma.get(expected.keys[i]);
        if (!got || !same_typed(*got, expected.vals[i])) guard_fail("lemma field " + expected.keys[i]);
    }
    const js::Value* rows = lemma.get("shells");
    if (!rows || !rows->is_array() || rows->arr.size() != shells.size()) guard_fail("lemma shell count");
    long sum = 0;
    for (size_t j = 0; j < rows->arr.size(); j++) {
        const js::Value& row = rows->arr[j];
        bool ok = row.is_object();
        if (ok) {
            const js::Value* si = row.get("shell_index");
            const js::Value* bx = row.get("boxes");
            const js::Value* ag = row.get("active_geometry_checks");
            const js::Value* ac = row.get("Arb_callbacks");
            const js::Value* ub = row.get("maximum_polynomial_upper_bound");
            ok = si && si->is_int() && si->as_i64() == (long)j && bx && bx->is_int() && bx->as_i64() > 0 && ag && ag->is_int() &&
                 ag->as_i64() == 0 && ac && ac->is_int() && ac->as_i64() == 0 && ub && ub->is_float() && std::isfinite(ub->f) && ub->f <= 0.0;
            if (ok) sum += bx->as_i64();
        }
        if (!ok) guard_fail("lemma shell " + std::to_string(j));
    }
    const js::Value* total = lemma.get("total_boxes");
    if (!total || !total->is_int() || total->as_i64() != sum) guard_fail("lemma box total");
    const js::Value* stored = proved(dim, digest);
    js::DumpOptions o;
    o.sort_keys = true;
    if (!stored || js::dump(*stored, o) != js::dump(lemma, o)) guard_fail("lemma record not produced by prove() in this process");
    js::Value record = js::Value::object();
    record.set("validated", js::Value::boolean(true));
    record.set("exact_polynomial_input_sha256", js::Value::str(digest));
    record.set("polynomial_boxes", js::Value::integer(sum));
    record.set("cap_source", js::Value::str("validated in-process lemma pass for these exact inputs"));
    return record;
}

}  // namespace polylemma
