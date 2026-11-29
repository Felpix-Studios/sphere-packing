// Driver for the D7 check. Run from the package folder (the one holding data/ and verify/):
//   run_d7 OUT_DIR [JOBS]            all five steps
//   run_d7 --quick OUT_DIR           all steps except the full verifier
//   run_d7 --fast OUT_DIR [JOBS]     verifier on all but six heavy (T) cubes
// --quick runs the endpoint step on the bundled receipt data/D7/receipt-2026-11-27.json. The earlier
// Python verifier wrote that receipt, so the step passes --receipt-from-earlier-verifier (the digest is
// pinned in earlier_verifier.hpp). Each step's exit code goes to OUT_DIR/exit_codes.txt. Exits 0 only
// if every step exits 0.
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>

#include "../common/cli.hpp"
#include "../common/util.hpp"
#include "identity.hpp"
#include "earlier_verifier.hpp"

static std::string OUT;
static int overall = 0;

static void append_line(const std::string& line) {
    std::cout << line << std::endl;
    FILE* f = std::fopen((OUT + "/exit_codes.txt").c_str(), "ab");
    if (f) {
        std::fputs((line + "\n").c_str(), f);
        std::fclose(f);
    }
}

static void step(const std::string& name, const std::vector<std::string>& argv) {
    long t0 = (long)std::time(nullptr);
    int rc = util::run(argv, OUT + "/" + name + ".log");
    append_line(name + " exit=" + std::to_string(rc) + " seconds=" + std::to_string((long)std::time(nullptr) - t0));
    if (rc != 0) overall = 1;
}

int main(int argc, char** argv) {
    bool quick = false, fast = false;
    int pos = 1;
    if (pos < argc && std::string(argv[pos]) == "--quick") { quick = true; pos++; }
    // --fast: run the verifier afresh on every component except the six heaviest (T) cubes, whose shipped
    // records in data/D7/heavy-components-2026-11-27 are reused. It reproves (D), (P) and (T) on 3,450 of the
    // 3,456 cubes. It is not the full check: the six cubes rest on the shipped records.
    if (pos < argc && std::string(argv[pos]) == "--fast") { fast = true; pos++; }
    const std::string SEEDED = "data/D7/heavy-components-2026-11-27";
    if ((quick && fast) || pos >= argc || argc > pos + (quick ? 1 : 2) || std::string(argv[pos]).rfind("--", 0) == 0) {
        std::cerr << "run_d7: usage: run_d7 [--quick | --fast] OUT_DIR [JOBS]" << std::endl;
        return 2;
    }
    OUT = argv[pos];
    std::string JOBS = pos + 1 < argc ? argv[pos + 1] : "4";
    const std::string CERT = "data/D7/D7_BONF_z160c_r2.json";
    if (!util::is_file(CERT) || !util::is_file("verify/cpp/D7/d7.cpp")) {
        std::cout << "run from the package folder preprints/D5-D7" << std::endl;
        return 2;
    }
    if (util::exists(OUT)) {
        std::cout << "refusing: " << OUT << " exists (use a new directory)" << std::endl;
        return 2;
    }
    util::mkdirs(OUT);
    const std::string BIN = cli::bin_dir();
    auto exe = [&](const char* name) { return BIN + "/" + name; };
    step("geometry", {exe("test_geometry_d7")});
    step("global_passage", {exe("check_d7_global_passage"), "8/5"});
    std::string RECEIPT, COMPONENTS;
    std::vector<std::string> endpoint_flags;
    if (quick) {
        RECEIPT = "data/D7/receipt-2026-11-27.json";
        endpoint_flags = {"--receipt-from-earlier-verifier"};  // the earlier Python verifier wrote the shipped receipt
    } else if (fast) {
        util::mkdirs(OUT + "/verifier/components");
        for (const auto& n : util::list_dir(SEEDED))
            if (n.size() >= 5 && n.compare(n.size() - 5, 5, ".json") == 0)
                util::write_file(OUT + "/verifier/components/" + n, util::read_file(SEEDED + "/" + n));
        step("verifier", {exe("verify_d7"), CERT, "--jobs", JOBS, "--n-pu", "8", "--n-t", "12", "--resume", "--out", OUT + "/verifier", "--receipt",
                          OUT + "/receipt.json", "--accept-shipped-records"});
        RECEIPT = OUT + "/receipt.json";
        COMPONENTS = OUT + "/verifier/components";
        endpoint_flags = {"--seeded-from-earlier-verifier"};
    } else {
        step("verifier", {exe("verify_d7"), CERT, "--jobs", JOBS, "--n-pu", "8", "--n-t", "12", "--out", OUT + "/verifier", "--receipt", OUT + "/receipt.json"});
        RECEIPT = OUT + "/receipt.json";
        COMPONENTS = OUT + "/verifier/components";
    }
    std::vector<std::string> ep{exe("endpoint_d7")};
    ep.insert(ep.end(), endpoint_flags.begin(), endpoint_flags.end());
    ep.push_back(CERT);
    ep.push_back(RECEIPT);
    ep.push_back(OUT + "/d7-endpoint.json");
    if (fast) {
        ep.push_back(COMPONENTS);
        ep.push_back(SEEDED);
    } else if (!COMPONENTS.empty()) {
        ep.push_back(COMPONENTS);
    }
    step("endpoint", ep);
    try {
        const auto endpoint = js::parse(util::read_file(OUT + "/d7-endpoint.json"));
        const std::string expected = quick ? "ENDPOINT_RECEIPT_ONLY_PASS" : fast ? "ENDPOINT_FAST_TIER_PASS" : "ENDPOINT_PASS";
        if (endpoint.at("status").as_str() != expected || endpoint.at("verifier_sha256").as_str() !=
            (quick ? d7::EARLIER_VERIFIER_SHA256 : d7::verifier_identity())) throw cli::SystemExit("unexpected endpoint status or identity");
        append_line("endpoint status=" + expected);
    } catch (const std::exception& error) {
        append_line("endpoint result failed: " + std::string(error.what()));
        overall = 1;
    }
    step("controls", {exe("test_controls_d7"), CERT, OUT + "/controls.json"});
    // The controls of the pinned earlier-verifier digest: one altered digest or flag at a time must be rejected.
    if (quick) step("digest_controls", {exe("test_digest_controls_d7"), "quick", CERT, RECEIPT, OUT + "/digest_controls.json"});
    else step("digest_controls", {exe("test_digest_controls_d7"), "run", CERT, RECEIPT, COMPONENTS, fast ? SEEDED : "-", OUT + "/digest_controls.json"});
    if (fast)
        append_line("FAST TIER ONLY, NOT THE FULL CHECK: (T) was not rerun on cubes T_0_11_11_11, T_0_2_10_11, T_0_2_9_11, T_0_3_11_11, "
                    "T_1_10_11_11, T_1_11_11_11; they rest on the shipped records in " + SEEDED);
    append_line("overall exit=" + std::to_string(overall));
    return overall;
}
