// Negative controls for the pinned verifier digest of the D7 quick and fast tiers.
//   test_digest_controls_d7 quick CERT RECEIPT OUT_JSON
//   test_digest_controls_d7 run CERT RECEIPT COMPONENT_DIR SEEDED_DIR OUT_JSON      (SEEDED_DIR is - for a full run)
//
// The shipped receipt and six heavy component records carry the digest of the earlier Python verifier
// (earlier_verifier.hpp). Three comparisons use that constant: the endpoint's check of the receipt
// (--receipt-from-earlier-verifier), the endpoint's check of the six seeded records
// (--seeded-from-earlier-verifier) and the verifier's choice of which checkpoint records --resume may
// reuse (--accept-shipped-records). Each control alters one recorded digest or one flag and requires the
// checker to reject (the endpoint exits 1) or to rerun the component (the verifier). Every case also
// has an unaltered twin that must be accepted, so a control cannot pass because the setup is broken.
//
// quick: CERT and the shipped receipt, endpoint only.
// run:   CERT, the receipt and component records of a finished run, in a scratch copy. For a fast-tier
//        run SEEDED_DIR is the folder of the six shipped records; for a full run it is "-".
#include <filesystem>
#include <iostream>
#include <string>
#include <vector>

#include "../common/cli.hpp"
#include "../common/json.hpp"
#include "../common/pyerr.hpp"
#include "../common/util.hpp"
#include "earlier_verifier.hpp"
#include "identity.hpp"

namespace {

struct Result {
    std::string control;
    bool behaved;
    std::string message;
};
std::vector<Result> results;

std::string bin(const char* name) { return util::join(cli::bin_dir(), name); }

std::string last_line(const std::string& text) {
    size_t end = text.size();
    while (end > 0 && (text[end - 1] == '\n' || text[end - 1] == '\r')) end--;
    size_t start = text.rfind('\n', end == 0 ? 0 : end - 1);
    start = start == std::string::npos ? 0 : start + 1;
    std::string line = text.substr(start, end - start);
    return line.size() > 200 ? line.substr(0, 200) : line;
}

std::string flip_last_digit(std::string hex) {
    hex.back() = hex.back() == '0' ? '1' : '0';
    return hex;
}

void report(const std::string& name, bool behaved, const std::string& message) {
    results.push_back({name, behaved, message});
    std::cout << (behaved ? "PASS " : "FAIL ") << name << ": " << message << std::endl;
}

// The endpoint must reject: exit 1 and the text names the failed check.
void expect_endpoint_reject(const std::string& name, const std::vector<std::string>& args, const std::string& needle) {
    std::vector<std::string> argv = {bin("endpoint_d7")};
    argv.insert(argv.end(), args.begin(), args.end());
    std::string output;
    int rc = util::run_capture(argv, output);
    std::string line = last_line(output);
    report(name, rc == 1 && output.find(needle) != std::string::npos, "exit " + std::to_string(rc) + ": " + line);
}

// The unaltered twin must pass.
void expect_endpoint_accept(const std::string& name, const std::vector<std::string>& args, const std::string& status) {
    std::vector<std::string> argv = {bin("endpoint_d7")};
    argv.insert(argv.end(), args.begin(), args.end());
    std::string output;
    int rc = util::run_capture(argv, output);
    report(name, rc == 0 && js::parse(output).at("status").as_str() == status, "exit " + std::to_string(rc) + ", expected " + status);
}

void copy_dir(const std::string& from, const std::string& to) {
    util::mkdirs(to);
    for (const auto& n : util::list_dir(from)) util::write_file(util::join(to, n), util::read_file(util::join(from, n)));
}

// Replace "verifier_sha256" (and "worker_verifier_sha256" when present) of a JSON file.
void set_digest(const std::string& path, const std::string& hex) {
    js::Value v = js::parse(util::read_file(path));
    v.set("verifier_sha256", js::Value::str(hex));
    if (v.get("worker_verifier_sha256")) v.set("worker_verifier_sha256", js::Value::str(hex));
    js::DumpOptions o;
    o.indent = 1;
    util::write_file(path, js::dump(v, o));
}

std::string read_digest(const std::string& path) { return js::parse(util::read_file(path)).at("verifier_sha256").s; }

const char* const SEEDED[6] = {"T_0_11_11_11", "T_0_2_10_11", "T_0_2_9_11", "T_0_3_11_11", "T_1_10_11_11", "T_1_11_11_11"};

}  // namespace

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        const char* usage =
            "usage: test_digest_controls_d7 quick CERT RECEIPT OUT_JSON | run CERT RECEIPT COMPONENT_DIR SEEDED_DIR OUT_JSON";
        if (argc < 2) throw cli::SystemExit(usage);
        const std::string mode = argv[1];
        const std::string earlier = d7::EARLIER_VERIFIER_SHA256;
        const std::string cpp_digest = d7::verifier_identity();
        const std::string FROM_EARLIER = "--receipt-from-earlier-verifier", SEEDED_EARLIER = "--seeded-from-earlier-verifier";
        std::string out_path;
        std::string td = util::make_temp_dir("d7digest.");
        auto tmp = [&](const std::string& name) { return util::join(td, name); };

        if (mode == "quick") {
            if (argc != 5) throw cli::SystemExit(usage);
            const std::string cert = argv[2], receipt = argv[3];
            out_path = argv[4];
            if (read_digest(receipt) != earlier) throw cli::SystemExit("the receipt does not carry the pinned earlier-verifier digest");
            expect_endpoint_accept("unaltered: shipped receipt with the earlier-verifier flag", {FROM_EARLIER, cert, receipt, tmp("a.json")}, "ENDPOINT_RECEIPT_ONLY_PASS");
            auto weaker_cert = js::parse(util::read_file(cert));
            auto weaker_receipt = js::parse(util::read_file(receipt));
            weaker_cert.set("claimed_density_bound", js::Value::str("1/2"));
            const auto weaker_bytes = js::dump(weaker_cert);
            weaker_receipt.set("claimed_density_bound", js::Value::str("1/2"));
            weaker_receipt.set("certificate_sha256", js::Value::str(util::sha256_hex(weaker_bytes)));
            weaker_receipt.set("verifier_sha256", js::Value::str(cpp_digest));
            util::write_file(tmp("weaker-cert"), weaker_bytes);
            util::write_file(tmp("weaker-receipt"), js::dump(weaker_receipt));
            expect_endpoint_reject("matched weaker claims", {tmp("weaker-cert"), tmp("weaker-receipt"), tmp("weaker-out")}, "publication ceiling");
            expect_endpoint_reject("shipped receipt without the earlier-verifier flag", {cert, receipt, tmp("b.json")}, "verifier digest");
            std::string changed = tmp("receipt_changed.json");
            util::write_file(changed, util::read_file(receipt));
            set_digest(changed, flip_last_digit(earlier));
            expect_endpoint_reject("receipt digest changed in its last digit", {FROM_EARLIER, cert, changed, tmp("c.json")}, "verifier digest");
            std::string stamped = tmp("receipt_cpp.json");
            util::write_file(stamped, util::read_file(receipt));
            set_digest(stamped, cpp_digest);
            expect_endpoint_reject("receipt stamped with the C++ verifier digest, flag names the earlier verifier",
                                   {FROM_EARLIER, cert, stamped, tmp("d.json")}, "verifier digest");
        } else if (mode == "run") {
            if (argc != 7) throw cli::SystemExit(usage);
            const std::string cert = argv[2], receipt = argv[3], comp = argv[4], seeded_dir = argv[5];
            out_path = argv[6];
            const bool fast = seeded_dir != "-";
            if (read_digest(receipt) != cpp_digest) throw cli::SystemExit("the receipt does not carry the current verifier identity");
            // the records the controls alter: the first record that is not one of the six
            std::string victim;
            for (const auto& n : util::list_dir(comp)) {
                std::string stem = n.substr(0, n.size() - 5);
                bool six = false;
                for (const char* s : SEEDED) six = six || stem == s;
                if (n.size() > 5 && n.substr(n.size() - 5) == ".json" && stem.rfind("T_1_", 0) == 0 && !six) { victim = stem; break; }
            }
            if (victim.empty()) throw cli::SystemExit("no component record found in " + comp);
            std::vector<std::string> base_flags;
            if (fast) base_flags.push_back(SEEDED_EARLIER);
            auto endpoint_args = [&](const std::string& receipt_path, const std::string& comp_dir, const std::string& seeded, std::vector<std::string> flags,
                                     const std::string& out) {
                flags.insert(flags.end(), {cert, receipt_path, out, comp_dir});
                if (fast) flags.push_back(seeded);
                return flags;
            };
            expect_endpoint_accept("unaltered: receipt and records of the run", endpoint_args(receipt, comp, seeded_dir, base_flags, tmp("e0.json")), fast ? "ENDPOINT_FAST_TIER_PASS" : "ENDPOINT_PASS");
            for (const auto& count : {js::Value::integer(fast ? 5 : 1), js::Value::real(fast ? 6.5 : 0.5)}) {
                auto altered = js::parse(util::read_file(receipt));
                altered.set("components_reused_from_checkpoint", count);
                util::write_file(tmp("reuse.json"), js::dump(altered));
                expect_endpoint_reject("unauthorized reuse count " + js::dump(count), endpoint_args(tmp("reuse.json"), comp, seeded_dir, base_flags, tmp("reuse-out")),
                                       fast ? "must reuse exactly" : "no reused components");
            }
            {
                auto altered = tmp("inventory");
                copy_dir(comp, altered);
                auto record = util::join(altered, victim + ".json");
                auto bytes = util::read_file(record);
                std::filesystem::remove(record);
                expect_endpoint_reject("missing record", endpoint_args(receipt, altered, seeded_dir, base_flags, tmp("missing")), "components missing");
                util::write_file(record, bytes);
                util::write_file(util::join(altered, "zz-duplicate.json"), bytes);
                expect_endpoint_reject("duplicate record", endpoint_args(receipt, altered, seeded_dir, base_flags, tmp("duplicate")), "duplicate component");
            }
            std::string changed = tmp("receipt_changed.json");
            util::write_file(changed, util::read_file(receipt));
            set_digest(changed, flip_last_digit(cpp_digest));
            expect_endpoint_reject("receipt digest changed in its last digit", endpoint_args(changed, comp, seeded_dir, base_flags, tmp("e1.json")),
                                   "verifier digest");
            expect_endpoint_reject("receipt must not carry the earlier digest: flag --receipt-from-earlier-verifier on a C++ receipt",
                                   endpoint_args(receipt, comp, seeded_dir, [&] { auto f = base_flags; f.push_back(FROM_EARLIER); return f; }(), tmp("e2.json")),
                                   "historical receipt is receipt-only");
            {  // one ordinary record stamped with the earlier digest: only the six seeded records may carry it
                std::string c2 = tmp("comp_earlier");
                copy_dir(comp, c2);
                set_digest(util::join(c2, victim + ".json"), earlier);
                expect_endpoint_reject("ordinary record " + victim + " stamped with the earlier digest", endpoint_args(receipt, c2, seeded_dir, base_flags, tmp("e3.json")),
                                       "ran on a different certificate or verifier");
            }
            if (fast) {
                expect_endpoint_reject("fast tier without --seeded-from-earlier-verifier", endpoint_args(receipt, comp, seeded_dir, {}, tmp("f1.json")),
                                       "needs --seeded-from-earlier-verifier");
                for (int variant = 0; variant < 2; variant++) {
                    std::string c2 = tmp(variant ? "comp_seeded_cpp" : "comp_seeded_changed"), s2 = tmp(variant ? "seeded_cpp" : "seeded_changed");
                    copy_dir(comp, c2);
                    copy_dir(seeded_dir, s2);
                    // both copies change the same way, so the byte comparison of the two passes and the digest check decides
                    for (const char* stem : {SEEDED[0]}) {
                        std::string digest = variant ? cpp_digest : flip_last_digit(earlier);
                        set_digest(util::join(c2, std::string(stem) + ".json"), digest);
                        set_digest(util::join(s2, std::string(stem) + ".json"), digest);
                    }
                    expect_endpoint_reject(variant ? "seeded record stamped with the C++ verifier digest" : "seeded record digest changed in its last digit",
                                           endpoint_args(receipt, c2, s2, base_flags, tmp(variant ? "f3.json" : "f2.json")), "differs from the shipped record");
                }
            }
            // The verifier: --resume reuses a record only if it carries this source's digest or, with
            // --accept-shipped-records, the pinned earlier digest. A record it does not accept is rerun.
            auto resume_run = [&](const std::string& name, const std::string& stamp, bool flag, const std::string& expect_to_run) {
                std::string dir = tmp("resume_" + name);
                copy_dir(comp, util::join(dir, "components"));
                if (!stamp.empty()) set_digest(util::join(util::join(dir, "components"), victim + ".json"), stamp);
                std::vector<std::string> argv = {bin("verify_d7"), cert, "--resume", "--out", dir, "--receipt", util::join(dir, "receipt.json"), "--jobs", "1", "--n-pu", "8", "--n-t", "12"};
                if (flag) argv.push_back("--accept-shipped-records");
                std::string output;
                int rc = util::run_capture(argv, output);
                bool seen = output.find(" " + expect_to_run + " to run") != std::string::npos;
                report("verifier --resume, " + name, rc == 0 && seen, "exit " + std::to_string(rc) + ", expected \"" + expect_to_run + " to run\": " + last_line(output));
            };
            if (!fast) resume_run("record with the earlier digest, no flag: rerun", earlier, false, "1");
            resume_run("ordinary record with the earlier digest and --accept-shipped-records: rerun", earlier, true, "1");
            resume_run("record with the earlier digest changed in its last digit and --accept-shipped-records: rerun", flip_last_digit(earlier), true, "1");
        } else {
            throw cli::SystemExit(usage);
        }
        std::error_code ignored;
        std::filesystem::remove_all(td, ignored);
        bool ok = true;
        for (const auto& r : results) ok = ok && r.behaved;
        js::Value out = js::Value::object();
        out.set("all_controls_behaved", js::Value::boolean(ok));
        js::Value arr = js::Value::array();
        for (const auto& r : results) {
            js::Value o = js::Value::object();
            o.set("control", js::Value::str(r.control));
            o.set("behaved", js::Value::boolean(r.behaved));
            o.set("message", js::Value::str(r.message));
            arr.push(o);
        }
        out.set("results", arr);
        js::DumpOptions d;
        d.indent = 1;
        util::write_file(out_path, js::dump(out, d) + "\n");
        std::cout << (ok ? "ALL DIGEST CONTROLS BEHAVED" : "SOME DIGEST CONTROL MISBEHAVED") << std::endl;
        return ok ? 0 : 1;
    });
}
