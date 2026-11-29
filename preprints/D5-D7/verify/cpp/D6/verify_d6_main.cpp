// verify_d6: command-line entry of the D6 checker, as `python3 verify_d6_bonferroni.py`.
//   verify_d6 CERT [--receipt PATH] [--quiet]
// Exits 0 only if every check succeeds; prints "VERIFICATION FAILED: ..." and exits 1 otherwise.
// A build with NDEBUG is the C++ analog of python -O and is refused ("run without -O").
#include <cstring>
#include <iostream>
#include <string>

#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "d6.hpp"

int main(int argc, char** argv) {
    if (cli::optimized_build()) {
        std::cerr << "run without -O: the checker uses assertions (C++: built with NDEBUG)\n";
        return 1;
    }
    std::string cert, receipt;
    bool have_receipt = false, quiet = false;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--receipt" && i + 1 < argc) { receipt = argv[++i]; have_receipt = true; }
        else if (a == "--quiet") quiet = true;
        else if (cert.empty() && a.rfind("--", 0) != 0) cert = a;
        else { std::cerr << "usage: verify_d6 CERT [--receipt PATH] [--quiet]\n"; return 2; }
    }
    if (cert.empty()) { std::cerr << "usage: verify_d6 CERT [--receipt PATH] [--quiet]\n"; return 2; }
    try {
        d6::init_module();
        d6::verify_certificate(cert, have_receipt ? &receipt : nullptr, !quiet);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "VERIFICATION FAILED: " << e.what() << "\n";
        return 1;
    }
}
