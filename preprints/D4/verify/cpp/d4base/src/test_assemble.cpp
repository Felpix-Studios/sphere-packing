// Mirrors verify/test_assemble.py: negative controls for assemble.
// Usage: test_assemble OUT_DIR   (OUT_DIR is a finished verify_all run; nothing in it is changed)
//
// Receipt controls copy OUT_DIR, damage one receipt or log, and require assemble to exit 1 with
// the expected message. Certificate controls also copy data/, point the copied receipts at the
// copy, and then change a certificate together with its receipt. Both unmodified copies must pass.
#include <filesystem>
#include <functional>
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "testkit.hpp"
#include "util.hpp"

namespace fs = std::filesystem;
namespace tk = d4::testkit;

namespace {

std::string g_assemble, g_data;

void edit(const std::string& path, const std::function<void(js::Value&)>& fn) {
    js::Value d = tk::load_json(path);
    fn(d);
    tk::write_text(path, tk::dumps(d));
}

js::Value S(const std::string& s) { return js::Value::str(s); }

struct ReceiptControl {
    std::string name;
    std::function<void(const std::string&)> fn;
    std::string expected;
};
struct CertControl {
    std::string name;
    std::function<void(const std::string&, const std::string&)> fn;
    std::string expected;
};

std::string J(const std::string& a, const std::string& b) { return util::join(a, b); }

// ---- receipt controls: (function, expected message)
std::vector<ReceiptControl> receipt_controls() {
    std::vector<ReceiptControl> v;
    v.push_back({"misleading_exit_suffix", [](const std::string& o) { tk::write_text(J(o, "logs/G25w_a22.log"), "did not exit 0\n"); }, "did not exit 0"});
    v.push_back({"missing_control_log", [](const std::string& o) { fs::remove(J(o, "logs/order_stat_negative_controls.log")); }, "missing log"});
    v.push_back({"failed_control_log", [](const std::string& o) { tk::write_text(J(o, "logs/typed_negative_controls.log"), "exit 1\n"); }, "did not exit 0"});
    v.push_back({"stale_radial_digest", [](const std::string& o) { edit(J(o, "order_stat/OS29.verified.json"), [](js::Value& r) { r.erase("cert_sha256"); }); }, "certificate digest mismatch"});
    v.push_back({"family_receipt_vector", [](const std::string& o) {
                     edit(J(o, "families/G25w_a22.verified.json"), [](js::Value& d) {
                         js::Value vecs = js::Value::array(), pair = js::Value::array();
                         pair.push(js::Value::integer(21)); pair.push(js::Value::integer(4));
                         vecs.push(pair);
                         d.set("vectors", vecs);
                     });
                 }, "wrong count vector"});
    v.push_back({"family_receipt_boolean_count", [](const std::string& o) {
                     edit(J(o, "families/F27b_a1.verified.json"), [](js::Value& d) {
                         js::Value vecs = js::Value::array(), pair = js::Value::array();
                         pair.push(js::Value::boolean(true)); pair.push(js::Value::integer(25));
                         vecs.push(pair);
                         d.set("vectors", vecs);
                     });
                 }, "wrong count vector"});
    v.push_back({"family_receipt_float_class", [](const std::string& o) {
                     edit(J(o, "families/F27b_a1.verified.json"), [](js::Value& d) {
                         js::Value cls = js::Value::array();
                         cls.push(js::Value::integer(0)); cls.push(js::Value::real(1.0));
                         d.set("cls", cls);
                     });
                 }, "classes differ"});
    v.push_back({"radial_receipt_float_degree", [](const std::string& o) {
                     edit(J(o, "order_stat/OS29.verified.json"), [](js::Value& d) { d.set("D", js::Value::real(12.0)); });
                 }, "receipt field D differs"});
    v.push_back({"family_receipt_duplicate_field", [](const std::string& o) {
                     std::string path = J(o, "families/F27b_a1.verified.json");
                     std::string text = tk::read_text(path);
                     tk::write_text(path, "{\"status\":\"PASS\"," + text.substr(1));
                 }, "duplicate JSON field 'status'"});
    v.push_back({"family_receipt_types", [](const std::string& o) {
                     edit(J(o, "families/F27b_a16.verified.json"), [](js::Value& d) { d.at("hi").at(1) = S("2.2403"); });
                 }, "wrong type ranges"});
    v.push_back({"radial_receipt_bound", [](const std::string& o) {
                     edit(J(o, "order_stat/OS29.verified.json"), [](js::Value& d) { d.at("bounds").at(0).set("m", S("-1")); });
                 }, "receipt bound 0 differs from the certificate"});
    v.push_back({"family_level", [](const std::string& o) {
                     edit(J(o, "families/F27b_a5.verified.json"), [](js::Value& d) { d.set("level", S("3")); });
                 }, "differ from the recorded run"});
    v.push_back({"swap_radial_receipts", [](const std::string& o) {
                     fs::copy_file(J(o, "order_stat/OS27_in.verified.json"), J(o, "order_stat/OS29.verified.json"), fs::copy_options::overwrite_existing);
                 }, "receipt is for another certificate"});
    v.push_back({"missing_family_receipt", [](const std::string& o) { fs::remove(J(o, "families/G25w_a20.verified.json")); }, "missing"});
    v.push_back({"family_receipt_of_other_member", [](const std::string& o) {
                     fs::copy_file(J(o, "families/F27b_a3.verified.json"), J(o, "families/F27b_a4.verified.json"), fs::copy_options::overwrite_existing);
                 }, "receipt is for another certificate"});
    v.push_back({"log_without_exit_0", [](const std::string& o) {
                     std::string p = J(o, "logs/G25w_a22.log");
                     std::string text = tk::read_text(p), out;
                     size_t i = 0;
                     while (true) {
                         size_t k = text.find("exit 0", i);
                         if (k == std::string::npos) { out += text.substr(i); break; }
                         out += text.substr(i, k - i) + "exit 1";
                         i = k + 6;
                     }
                     tk::write_text(p, out);
                 }, "did not exit 0"});
    v.push_back({"radial_receipt_failed", [](const std::string& o) {
                     edit(J(o, "order_stat/CC27_mid.verified.json"), [](js::Value& d) { d.set("status", S("FAIL")); });
                 }, "status is not PASS"});
    v.push_back({"typed_receipt_failed", [](const std::string& o) {
                     edit(J(o, "families/G25w_a22.verified.json"), [](js::Value& d) { d.set("status", S("FAIL")); });
                 }, "status is not PASS"});
    return v;
}

// ---- certificate controls: the certificate and its receipt change together
void both(const std::string& o, const std::string& d, const std::string& name, const std::function<void(js::Value&)>& fn) {
    edit(J(d, "order_stat/" + name + ".json"), fn);
    edit(J(o, "order_stat/" + name + ".verified.json"), fn);
}

std::vector<CertControl> cert_controls() {
    std::vector<CertControl> v;
    v.push_back({"stale_family_input", [](const std::string&, const std::string& d) {
                     std::string path = J(d, "families/F27b_a7_0.cert.json");
                     tk::write_text(path, tk::read_text(path) + "\n");
                 }, "certificate digest mismatch"});
    v.push_back({"os29_m_positive", [](const std::string& o, const std::string& d) {
                     both(o, d, "OS29", [](js::Value& c) { c.at("bounds").at(0).set("m", S("1/100")); });
                 }, "OS29: needs m <= 0"});
    v.push_back({"os25_not_monotone", [](const std::string& o, const std::string& d) {
                     both(o, d, "OS25_a14", [](js::Value& c) {
                         js::Value m0 = c.at("bounds").at(0).at("m"), m1 = c.at("bounds").at(1).at("m");
                         c.at("bounds").at(0).set("m", m1);
                         c.at("bounds").at(1).set("m", m0);
                     });
                 }, "OS25_a14: needs m on W1 at most m on N"});
    v.push_back({"os29_short_range", [](const std::string& o, const std::string& d) {
                     both(o, d, "OS29", [](js::Value& c) {
                         c.set("dmax", S("244/100"));
                         c.at("bounds").at(0).set("hi", S("244/100"));
                     });
                 }, "OS29: wrong dmax"});
    v.push_back({"far_interval_moved", [](const std::string& o, const std::string& d) {
                     both(o, d, "OS24_far", [](js::Value& c) { c.at("bounds").at(1).set("lo", S("11/5")); });
                 }, "OS24_far: certificate bound 1 is not"});
    v.push_back({"far_first_interval_short", [](const std::string& o, const std::string& d) {
                     both(o, d, "OS24_far", [](js::Value& c) { c.at("bounds").at(0).set("hi", S("2445/1000")); });
                 }, "OS24_far: certificate bound 0 is not"});
    v.push_back({"cc27_outer_interval_moved", [](const std::string& o, const std::string& d) {
                     both(o, d, "CC27_mid", [](js::Value& c) { c.at("bounds").at(2).set("lo", S("229/100")); });
                 }, "CC27_mid: certificate bound 2 is not"});
    v.push_back({"cc27_alpha_changed", [](const std::string& o, const std::string& d) {
                     both(o, d, "CC27_mid", [](js::Value& c) { c.at("bounds").at(0).set("alpha", S("1")); });
                 }, "CC27_mid: certificate bound 0 is not"});
    v.push_back({"cc27_theta_one", [](const std::string& o, const std::string& d) {
                     both(o, d, "CC27_mid", [](js::Value& c) { c.set("theta", S("1")); });
                 }, "CC27_mid: wrong theta"});
    v.push_back({"family_types_changed", [](const std::string& o, const std::string& d) {
                     auto fn = [](js::Value& c) { c.at("hi").at(1) = S("2.25"); };
                     edit(J(d, "families/G25w_a22_0.cert.json"), fn);
                     edit(J(o, "families/G25w_a22.verified.json"), fn);
                 }, "wrong type ranges"});
    v.push_back({"family_point_count_changed", [](const std::string& o, const std::string& d) {
                     auto fn = [](js::Value& c) { c.set("M", js::Value::integer(26)); };
                     edit(J(d, "families/G25w_a22_0.cert.json"), fn);
                     edit(J(o, "families/G25w_a22.verified.json"), fn);
                 }, "wrong number of points"});
    v.push_back({"recorded_level_changed", [](const std::string&, const std::string& d) {
                     edit(J(d, "recorded.json"), [](js::Value& c) { c.at("typed_levels").set("G25w_a22", S("3")); });
                 }, "differ from the recorded run"});
    v.push_back({"recorded_L_changed", [](const std::string&, const std::string& d) {
                     edit(J(d, "recorded.json"), [](js::Value& c) { c.set("L_global", S("3")); });
                 }, "L differs from the recorded run"});
    v.push_back({"family_certificate_missing", [](const std::string&, const std::string& d) { fs::remove(J(d, "families/F27b_a7_0.cert.json")); }, "missing"});
    return v;
}

std::string replace_all(std::string s, const std::string& from, const std::string& to) {
    size_t i = 0;
    while ((i = s.find(from, i)) != std::string::npos) { s.replace(i, from.size(), to); i += to.size(); }
    return s;
}

// Make the copied receipts name the certificates of the copied data folder.
void retarget(const std::string& o, const std::string& d) {
    for (const std::string& name : util::list_dir(J(o, "order_stat"))) {
        const std::string suffix = ".verified.json";
        if (name.size() < suffix.size() || name.compare(name.size() - suffix.size(), suffix.size(), suffix) != 0) continue;
        edit(J(J(o, "order_stat"), name), [&](js::Value& r) { r.set("cert", S(J(J(d, "order_stat"), replace_all(name, ".verified.json", ".json")))); });
    }
    for (const std::string& name : util::list_dir(J(o, "families"))) {
        const std::string suffix = ".verified.json";
        if (name.size() < suffix.size() || name.compare(name.size() - suffix.size(), suffix.size(), suffix) != 0) continue;
        edit(J(J(o, "families"), name), [&](js::Value& r) { r.set("cert", S(J(J(d, "families"), replace_all(name, ".verified.json", "_0.cert.json")))); });
    }
}

tk::RunResult run(const std::string& out, const std::string& scratch, const std::string* data = nullptr) {
    std::vector<std::string> cmd = {g_assemble, out};
    if (data) { cmd.push_back("--data"); cmd.push_back(*data); }
    return tk::run_capture(cmd, scratch);
}

std::string pad38(const std::string& s) { return tk::pad_right(s, 38); }

int test_assemble_main(int argc, char** argv) {
    if (argc != 2) d4::exit_message("usage: test_assemble OUT_DIR");
    std::string src = util::resolve(argv[1]);
    std::string pkg = d4::package_root();
    std::string DATA = J(pkg, "data");
    g_assemble = J(util::self_exe_dir(), "assemble");
    std::vector<std::string> failed;
    tk::TempDir tmp_dir;
    const std::string tmp = tmp_dir.path();
    std::string base = J(tmp, "base");
    tk::copy_tree(src, base, "GLOBAL_ASSEMBLY_RESULT.json");
    auto r = run(base, tmp);
    std::cout << "unmodified copy of the run             exit " << r.code << " (must be 0)" << std::endl;
    if (r.code != 0) {
        failed.push_back("unmodified copy");
        std::cout << tk::tail(r.output, 400) << std::endl;
    }
    tk::remove_if_exists(J(base, "GLOBAL_ASSEMBLY_RESULT.json"));
    auto rcs = receipt_controls();
    for (const auto& control : rcs) {
        std::string work = J(tmp, control.name);
        tk::copy_tree(base, work);
        control.fn(work);
        auto res = run(work, tmp);
        bool ok = res.code == 1 && res.output.find(control.expected) != std::string::npos && !util::exists(J(work, "GLOBAL_ASSEMBLY_RESULT.json"));
        std::cout << pad38(control.name) << " exit " << res.code << " (must be 1, with: " << control.expected << ")" << std::endl;
        if (!ok) {
            failed.push_back(control.name);
            std::cout << tk::tail(res.output, 400) << std::endl;
        }
        tk::remove_tree(work);
    }

    std::string base_data = J(tmp, "base_data");
    tk::copy_tree(DATA, base_data);
    std::string base2 = J(tmp, "base2");
    tk::copy_tree(base, base2);
    retarget(base2, base_data);
    r = run(base2, tmp, &base_data);
    std::cout << "unmodified copy of the run and of data exit " << r.code << " (must be 0)" << std::endl;
    if (r.code != 0) {
        failed.push_back("unmodified copy with data");
        std::cout << tk::tail(r.output, 400) << std::endl;
    }
    tk::remove_if_exists(J(base2, "GLOBAL_ASSEMBLY_RESULT.json"));
    auto ccs = cert_controls();
    for (const auto& control : ccs) {
        std::string work = J(tmp, control.name), wdata = J(tmp, control.name + "_data");
        tk::copy_tree(base, work);
        tk::copy_tree(base_data, wdata);
        retarget(work, wdata);
        control.fn(work, wdata);
        if (control.name != "stale_family_input") {
            for (const char* sub : {"order_stat", "families"}) {
                for (const std::string& name : util::list_dir(J(work, sub))) {
                    const std::string suffix = ".verified.json";
                    if (name.size() < suffix.size() || name.compare(name.size() - suffix.size(), suffix.size(), suffix) != 0) continue;
                    std::string receipt = J(J(work, sub), name);
                    js::Value rec = tk::load_json(receipt);
                    std::string certificate = rec.at("cert").as_str();
                    if (util::exists(certificate)) {
                        std::string digest = util::sha256_hex(util::read_file(certificate));
                        edit(receipt, [&](js::Value& record) { record.set("cert_sha256", S(digest)); });
                    }
                }
            }
        }
        auto res = run(work, tmp, &wdata);
        bool ok = res.code == 1 && res.output.find(control.expected) != std::string::npos && !util::exists(J(work, "GLOBAL_ASSEMBLY_RESULT.json"));
        std::cout << pad38(control.name) << " exit " << res.code << " (must be 1, with: " << control.expected << ")" << std::endl;
        if (!ok) {
            failed.push_back(control.name);
            std::cout << tk::tail(res.output, 400) << std::endl;
        }
        tk::remove_tree(work);
        tk::remove_tree(wdata);
    }
    size_t n = rcs.size() + ccs.size();
    if (failed.empty()) {
        std::cout << "ALL " << n << " ASSEMBLY CONTROLS FAILED AS REQUIRED" << std::endl;
        return 0;
    }
    std::string s = "ASSEMBLY CONTROL CHECK FAILED: ";
    for (size_t i = 0; i < failed.size(); i++) s += (i ? ", " : "") + failed[i];
    std::cout << s << std::endl;
    return 1;
}

}  // namespace

int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment();
        return test_assemble_main(argc, argv);
    });
}
