// b24_ps: build the polynomials P_{k1,k2}(S) (n = 4) for every irrep lambda with |lambda| <= d1 and write
// them to OUTDIR, one file per (lambda, k1, k2) with k1 >= k2 (the pairs the Julia code stores), plus
// OUTDIR/MANIFEST.txt. One lambda at a time; nothing six-variable is ever built.
//
// usage: b24_ps --d1 N --out OUTDIR [--only l1,l2] [--no-symmetry-check] [--all-pairs]
#include "../src/ps.hpp"
#include <chrono>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sys/resource.h>
#include <sys/stat.h>

using namespace b24;

static long peak_rss_mb() {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    return ru.ru_maxrss / (1024 * 1024);  // macOS reports bytes
}

int main(int argc, char** argv) {
    try {
        int d1 = -1;
        std::string out;
        bool sym = true, all_pairs = false;
        int only1 = -1, only2 = -1;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--d1" && i + 1 < argc) d1 = std::atoi(argv[++i]);
            else if (a == "--out" && i + 1 < argc) out = argv[++i];
            else if (a == "--no-symmetry-check") sym = false;
            else if (a == "--all-pairs") all_pairs = true;
            else if (a == "--only" && i + 1 < argc) {
                if (std::sscanf(argv[++i], "%d,%d", &only1, &only2) != 2) fail("bad --only");
            } else fail("unknown argument " + a);
        }
        if (d1 < 0 || d1 > 30 || out.empty()) fail("usage: b24_ps --d1 N --out OUTDIR [--only l1,l2] [--no-symmetry-check] [--all-pairs]");
        mkdir(out.c_str(), 0755);
        PSContext PC;
        std::ofstream man(out + "/MANIFEST.txt.tmp");
        man << "# b24_ps manifest: n=4 t=2 d1=" << d1 << " symmetry_check=" << (sym ? 1 : 0) << "\n";
        man << "# lambda1 lambda2 npairs max_terms_9var max_terms_7var total_terms_written seconds\n";
        auto T0 = std::chrono::steady_clock::now();
        long nfiles = 0;
        for (auto& L : irreps(d1)) {
            if (only1 >= 0 && !(L.l1 == only1 && L.l2 == only2)) continue;
            std::map<std::pair<int, int>, PSPoly*> P;
            PSStats st;
            compute_PS(L, PC, P, sym, &st);
            long terms = 0, np = 0;
            for (auto& [k, poly] : P) {
                if (k.first >= k.second || all_pairs) {
                    write_PS(out + "/" + ps_filename(L, k.first, k.second), *poly);
                    terms += fmpq_mpoly_length(poly->p, PC.ctx);
                    np++;
                    nfiles++;
                }
                delete poly;
            }
            man << L.l1 << ' ' << L.l2 << ' ' << np << ' ' << st.max_terms_9var << ' ' << st.max_terms_7var << ' ' << terms
                << ' ' << st.seconds << "\n";
            man.flush();
            std::cerr << "lambda=(" << L.l1 << "," << L.l2 << ") pairs=" << np << " terms=" << terms
                      << " max9=" << st.max_terms_9var << " t=" << st.seconds << "s rss=" << peak_rss_mb() << "MB\n";
        }
        double tt = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
        man << "# done files=" << nfiles << " seconds=" << tt << " peak_rss_mb=" << peak_rss_mb() << "\n";
        man.close();
        if (!man) fail("manifest write failed");
        if (std::rename((out + "/MANIFEST.txt.tmp").c_str(), (out + "/MANIFEST.txt").c_str()) != 0) fail("rename manifest");
        std::cout << "COMPLETE b24_ps d1=" << d1 << " files=" << nfiles << " seconds=" << tt << " peak_rss_mb=" << peak_rss_mb()
                  << "\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAILED: " << e.what() << "\n";
        return 1;
    }
}
