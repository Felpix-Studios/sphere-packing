// C++ port of verify/controls/test_nan_core.py: the pinned polynomial core fails closed on
// nonfinite coefficients. Compiles verify/D5/polynomial_core.cpp with the production flags and a
// shim over its internal maxima, loads it, and requires +inf for tensors with NaN or inf and a
// passing IEEE environment check. Also requires the D5 and D6 copies to be identical.
#include <dlfcn.h>
#include <stdlib.h>
#include <unistd.h>

#include <cmath>

#include "../common/cli.hpp"
#include "../common/polylemma.hpp"
#include "../common/pyfloat.hpp"

using py::require;

int main() {
    return cli::run_main([&]() -> int {
        std::string package = cli::package_root();
        std::string core = util::join(package, "verify/D5/polynomial_core.cpp");
        require(util::read_file(core) == util::read_file(util::join(package, "verify/D6/polynomial_core.cpp")), "D5 and D6 cores differ");
        std::string tmp = util::make_temp_dir("nan_core_");
        std::string shim = tmp + "/shim.cpp", so = tmp + "/shim.so";
        util::write_file(shim, "#include \"" + core + "\"\nextern \"C\" { double ub(const double* B,int n,double e){return tensor_ub(B,n,e);}"
                                                      " double mx(const double* B,int n,double e){return tensor_max_abs(B,n,e);} int env(){return check_ieee_env();} }\n");
        std::string output;
        require(util::run_capture({polylemma::core_compiler(), "-O3", "-std=c++17", "-ffp-contract=off", "-fno-fast-math", "-shared", "-fPIC", shim, "-o", so}, output) == 0, output);
        void* lib = ::dlopen(so.c_str(), RTLD_NOW | RTLD_LOCAL);
        require(lib != nullptr, "shim load failed");
        typedef double (*Fn)(const double*, int, double);
        typedef int (*Env)();
        Fn ub = (Fn)::dlsym(lib, "ub"), mx = (Fn)::dlsym(lib, "mx");
        Env env = (Env)::dlsym(lib, "env");
        require(ub && mx && env);
        double v[3] = {NAN, -1.0, -2.0}, w[3] = {-1.0, INFINITY, -2.0}, g[3] = {-1.0, -2.0, -3.0};
        double a = ub(v, 3, 0.0), b = mx(v, 3, 0.0), c = ub(w, 3, 0.0), d = ub(g, 3, 0.0);
        int e = env();
        js::Value out = js::Value::object();
        out.set("tensor_ub[NaN,-1,-2]", js::Value::real(a));
        out.set("tensor_max_abs[NaN,-1,-2]", js::Value::real(b));
        out.set("tensor_ub[-1,inf,-2]", js::Value::real(c));
        out.set("tensor_ub[-1,-2,-3]", js::Value::real(d));
        out.set("check_ieee_env", js::Value::integer(e));
        std::cout << js::dump_indent2(out) << std::endl;
        ::dlclose(lib);
        util::remove_file(shim);
        util::remove_file(so);
        ::rmdir(tmp.c_str());
        require(a == INFINITY && b == INFINITY && c == INFINITY);
        require(-1.0 <= d && d < 0.0);
        require(e == 1);
        std::cout << "NAN CORE CONTROLS: PASS" << std::endl;
        return 0;
    });
}
