// verify_d7: command-line entry of the D7 checker.
//   verify_d7 CERT [--receipt PATH] [--out DIR] [--resume] [--jobs N] [--n-pd N] [--n-pu N] [--n-t N] [--quiet]
//             [--accept-shipped-records]
// Exits 0 only if every check succeeds; prints "VERIFICATION FAILED: ..." and exits 1 otherwise.
// A usage error exits 2, as argparse does. --accept-shipped-records is the one addition: the fast tier
// reuses six shipped component records written by the earlier Python verifier, so --resume also
// accepts records stamped with the pinned SHA-256 in earlier_verifier.hpp (never any other hash).
#include <cerrno>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

#include "../common/pyerr.hpp"
#include "../common/util.hpp"
#include "d7.hpp"
#include "earlier_verifier.hpp"

static int usage_error(const std::string& msg) {
    std::cerr << "usage: verify_d7 [-h] [--receipt RECEIPT] [--out OUT] [--resume] [--jobs JOBS] [--n-pd N_PD] [--n-pu N_PU] [--n-t N_T] [--quiet] cert\n"
              << "verify_d7: error: " << msg << "\n";
    return 2;
}

// argparse type=int: Python int(text) for ASCII text: surrounding whitespace, a sign, digits with single underscores
// between digits. A value beyond 18 digits becomes +-2^62, which the range check of the verifier rejects as Python's does.
static bool parse_int(const std::string& text, long& out) {
    size_t a = 0, b = text.size();
    auto ws = [](char c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f'; };
    while (a < b && ws(text[a])) a++;
    while (b > a && ws(text[b - 1])) b--;
    bool neg = false;
    if (a < b && (text[a] == '+' || text[a] == '-')) neg = text[a++] == '-';
    if (a >= b) return false;
    std::string digits;
    bool prev_digit = false;
    for (size_t i = a; i < b; i++) {
        char c = text[i];
        if (c >= '0' && c <= '9') { digits.push_back(c); prev_digit = true; }
        else if (c == '_' && prev_digit && i + 1 < b && text[i + 1] >= '0' && text[i + 1] <= '9') prev_digit = false;
        else return false;
    }
    if (digits.size() > 18) {
        out = neg ? -(1L << 62) : (1L << 62);
        return true;
    }
    out = std::strtol(digits.c_str(), nullptr, 10);
    if (neg) out = -out;
    return true;
}

int main(int argc, char** argv) {
    std::string cert, receipt;
    bool have_receipt = false, quiet = false, accept_shipped = false;
    d7::VerifyOptions opt;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i], val;
        bool has_val = false;
        size_t eq = a.find('=');
        if (a.rfind("--", 0) == 0 && eq != std::string::npos) {
            val = a.substr(eq + 1);
            a = a.substr(0, eq);
            has_val = true;
        }
        if (a == "-h" || a == "--help") {
            std::cout << "usage: verify_d7 [-h] [--receipt RECEIPT] [--out OUT] [--resume] [--jobs JOBS] [--n-pd N_PD] [--n-pu N_PU] [--n-t N_T] [--quiet] cert\n";
            return 0;
        }
        if (a.size() > 2 && a.rfind("--", 0) == 0) {  // argparse accepts a unique prefix of a long option
            static const char* names[] = {"--help", "--receipt", "--out", "--resume", "--jobs", "--n-pd", "--n-pu", "--n-t", "--quiet"};
            std::vector<std::string> hits;
            bool exact = false;
            for (const char* n : names) {
                std::string full = n;
                if (full == a) { exact = true; break; }
                if (full.rfind(a, 0) == 0) hits.push_back(full);
            }
            if (!exact && a != "--accept-shipped-records") {
                if (hits.size() == 1) a = hits[0];
                else if (hits.size() > 1) return usage_error("ambiguous option: " + a);
            }
            if (a == "--help") {
                std::cout << "usage: verify_d7 [-h] [--receipt RECEIPT] [--out OUT] [--resume] [--jobs JOBS] [--n-pd N_PD] [--n-pu N_PU] [--n-t N_T] [--quiet] cert\n";
                return 0;
            }
        }
        auto need = [&](const char* name) -> bool {
            if (has_val) return true;
            if (i + 1 >= argc) { usage_error(std::string("argument ") + name + ": expected one argument"); return false; }
            val = argv[++i];
            return true;
        };
        long n = 0;
        if (a == "--receipt") { if (!need("--receipt")) return 2; receipt = val; have_receipt = true; }
        else if (a == "--out") { if (!need("--out")) return 2; opt.out_dir = val; opt.have_out = true; }
        else if (a == "--resume") opt.resume = true;
        else if (a == "--quiet") quiet = true;
        else if (a == "--jobs" || a == "--n-pd" || a == "--n-pu" || a == "--n-t") {
            if (!need(a.c_str())) return 2;
            if (!parse_int(val, n)) return usage_error("argument " + a + ": invalid int value: '" + val + "'");
            if (a == "--jobs") opt.jobs = n; else if (a == "--n-pd") opt.n_pd = n; else if (a == "--n-pu") opt.n_pu = n; else opt.n_t = n;
        } else if (a == "--accept-shipped-records") {
            if (has_val) return usage_error("argument --accept-shipped-records: ignored explicit argument '" + val + "'");
            accept_shipped = true;
        }
        else if (a.rfind("--", 0) != 0 && cert.empty()) cert = argv[i];
        else return usage_error("unrecognized arguments: " + std::string(argv[i]));
    }
    if (cert.empty()) return usage_error("the following arguments are required: cert");
    opt.verbose = !quiet;
    try {
        d7::require_no_ndebug();
        if (accept_shipped) opt.foreign_verifier_sha256.push_back(d7::EARLIER_VERIFIER_SHA256);
        d7::init_module();
        js::Value receipt_value = d7::verify_certificate(cert, opt);
        if (have_receipt) util::write_file(receipt, js::dump_indent2(receipt_value) + "\n");
        return 0;
    } catch (const py::Exception& e) {
        std::cerr << "VERIFICATION FAILED: " << d7::short_type_name(e.type_name()) << ": " << e.what() << std::endl;
        return 1;
    } catch (const std::exception& e) {
        std::cerr << "VERIFICATION FAILED: Exception: " << e.what() << std::endl;
        return 1;
    }
}
