// verify_d5: command-line entry of the D5 checker, as `python3 verify_d5_bonferroni.py`.
//   verify_d5 CERT [--receipt PATH] [--quiet]
// Exits 0 only if every check succeeds; prints "VERIFICATION FAILED: ..." and exits 1 otherwise.
#include <cstring>
#include <iostream>
#include <string>

#include "../common/pyerr.hpp"
#include "d5.hpp"

int main(int argc, char** argv) {
    std::string cert, receipt;
    bool have_receipt = false, quiet = false;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--receipt" && i + 1 < argc) { receipt = argv[++i]; have_receipt = true; }
        else if (a == "--quiet") quiet = true;
        else if (cert.empty() && a.rfind("--", 0) != 0) cert = a;
        else { std::cerr << "usage: verify_d5 CERT [--receipt PATH] [--quiet]\n"; return 2; }
    }
    if (cert.empty()) { std::cerr << "usage: verify_d5 CERT [--receipt PATH] [--quiet]\n"; return 2; }
    try {
        d5::init_module();
        d5::verify_certificate(cert, have_receipt ? &receipt : nullptr, !quiet);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "VERIFICATION FAILED: " << e.what() << "\n";
        return 1;
    }
}
