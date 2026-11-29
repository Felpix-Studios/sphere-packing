// Port of the main process of verify/graph/work/active/g-a74ebb3957e4/check_d4_slack.py: it runs the three
// stages and the shared-00 replay, compares each result with the stored and the November 24 results,
// recomputes the four payment coefficients, evaluates the prefix-22 assembly and compares the base receipts.
#include <algorithm>
#include <filesystem>
#include <iostream>
#include <atomic>
#include <thread>

#include <stdlib.h>
#include <unistd.h>

#include "d4common.hpp"
#include "pyerr.hpp"
#include "slack.hpp"
#include "stages.hpp"
#include "stage_model.hpp"
#include "util.hpp"

namespace d4s {

namespace {

// assert cond, msg: explicit and never compiled out
void check(bool cond, const std::string& message) {
    if (!cond) throw py::AssertionError(message);
}

// math_fields(value): drop the keys that differ between runs at every dictionary level
js::Value math_fields(const js::Value& value) {
    if (value.is_object()) {
        js::Value out = js::Value::object();
        for (size_t i = 0; i < value.keys.size(); i++) {
            const std::string& k = value.keys[i];
            if (k == "cert" || k == "candidate" || k == "cert_sha256" || k == "seconds" || k == "total_seconds") continue;
            out.set(k, math_fields(value.vals[i]));
        }
        return out;
    }
    if (value.is_array()) {
        js::Value out = js::Value::array();
        for (const js::Value& v : value.arr) out.push(math_fields(v));
        return out;
    }
    return value;
}

// sorted(path for path in root.rglob('*') if path.is_file())
void rglob_files(const std::string& root, const std::string& rel, std::vector<std::string>& out) {
    std::string dir = rel.empty() ? root : util::join(root, rel);
    for (const std::string& name : util::list_dir(dir)) {
        std::string r = rel.empty() ? name : rel + "/" + name;
        std::string full = util::join(root, r);
        if (util::is_dir(full)) rglob_files(root, r, out);
        else if (util::is_file(full)) out.push_back(r);
    }
}

bool ends_with(const std::string& s, const std::string& suffix) { return s.size() >= suffix.size() && s.compare(s.size() - suffix.size(), suffix.size(), suffix) == 0; }

struct Scratch {
    std::string path;
    Scratch() {
        std::string tmpl = util::temp_dir() + "/d4slack_XXXXXX";
        std::vector<char> buf(tmpl.begin(), tmpl.end());
        buf.push_back('\0');
        if (!mkdtemp(buf.data())) throw py::Exception("cannot create a temporary folder");
        path = buf.data();
    }
    ~Scratch() {
        std::error_code ec;
        std::filesystem::remove_all(path, ec);
    }
};

const char* STAGE_KEYS[3][4] = {{"residuals", "residuals_replay_v2", "residuals2", "residuals"},
                                {"contacts", "contacts_replay", "contacts", "contacts"},
                                {"graph-anchor", "graph_anchor_replay", "graph-anchor2", "graph_anchor"}};

const char* LAYER = "work/active/g-aa0defb93b9f/d4/cc27-mid/schur/residual-5555/sign-5746/full-review-2/result.json";

}  // namespace

int check_d4_slack(const std::string* base, const StageRunner& launch) {
    const Paths& P = paths();
    js::Value census = read_bytes_json(pjoin(P.prior, "d4/fresh/result.json"));
    const std::string stored = pjoin(P.root, "work/active/g-be7e8e1fddc7/d4");
    std::vector<std::pair<std::string, js::Value>> fresh;
    Scratch scratch;
    // The three stages and the shared-00 replay read only shipped files and write to separate folders, so they
    // run at the same time. Each is still its own process with its own checks.
    // D4_SLACK_JOBS (default 4, as in the Python) bounds how many stage processes run at once.
    std::vector<StageOutput> outputs(4);
    {
        size_t jobs = 4;
        if (const char* env = getenv("D4_SLACK_JOBS")) {
            const long v = strtol(env, nullptr, 10);
            if (v >= 1 && v <= 4) jobs = (size_t)v;
        }
        std::atomic<size_t> next{0};
        auto worker = [&] {
            for (size_t i = next++; i < 4; i = next++) {
                if (i < 3) outputs[i] = launch(STAGE_KEYS[i][0], util::join(scratch.path, STAGE_KEYS[i][1]));
                else outputs[3] = launch("shared00", util::join(scratch.path, "shared00"));
            }
        };
        std::vector<std::thread> threads;
        for (size_t j = 0; j < jobs; j++) threads.emplace_back(worker);
        for (std::thread& t : threads) t.join();
    }
    for (size_t i = 0; i < 3; i++) {
        const std::string stage = STAGE_KEYS[i][0], replay = STAGE_KEYS[i][1], keep = STAGE_KEYS[i][2], key = STAGE_KEYS[i][3];
        const StageOutput& run = outputs[i];
        std::string out = util::join(scratch.path, replay);
        check(run.code == 0 && run.out.find("PORTABLE STAGE PASS " + stage) != std::string::npos,
              stage + ": " + run.out.substr(run.out.size() > 2000 ? run.out.size() - 2000 : 0) + run.err.substr(run.err.size() > 2000 ? run.err.size() - 2000 : 0));
        js::Value result = read_bytes_json(util::join(out, "result.json"));
        std::string replayed = pjoin(P.slack, replay + "/result.json");
        check(util::sha256_hex(util::read_file(replayed)) == census.at("sha256").at(key).as_str(), replay + ": digest differs from census receipt");
        check(js::equal(math_fields(result), math_fields(read_bytes_json(replayed))), stage + ": differs from the November 24 replay");
        check(js::equal(math_fields(result), math_fields(read_bytes_json(util::join(util::join(stored, keep), "result.json")))), stage + ": differs from stored result");
        fresh.push_back({stage, result});
        std::cout << "PASS stage " << stage << std::endl;
    }
    {
        std::string out = util::join(scratch.path, "shared00");
        const StageOutput& run = outputs[3];
        check(run.code == 0 && run.out.find("PORTABLE SHARED00 PASS") != std::string::npos,
              "shared00: " + run.out.substr(run.out.size() > 2000 ? run.out.size() - 2000 : 0) + run.err.substr(run.err.size() > 2000 ? run.err.size() - 2000 : 0));
        std::string layer_receipt = pjoin(P.root, LAYER);
        check(js::equal(math_fields(read_bytes_json(util::join(out, "result.json"))), math_fields(read_bytes_json(layer_receipt))),
              "shared-00 replay differs from the stored triangle-floor receipt");
        std::cout << "PASS shared-00 replay of the triangle floor" << std::endl;
    }
    const std::string& package = P.pkg;
    {
        const std::pair<std::string, long> copies[2] = {{pjoin(P.root, "work/d4/simplified-truncated-voronoi/package/data"), 44},
                                                        {pjoin(P.root, "github-repo/preprints/D4/data"), 1}};
        for (const auto& c : copies) {
            std::vector<std::string> files;
            rglob_files(c.first, "", files);
            std::sort(files.begin(), files.end());
            bool ok = (long)files.size() == c.second;
            for (size_t i = 0; ok && i < files.size(); i++) ok = util::read_file(util::join(c.first, files[i])) == util::read_file(util::join(util::join(package, "data"), files[i]));
            check(ok, "certificate copies in " + relative_to(c.first, P.slack) + " differ from data/");
        }
        std::cout << "PASS 45 certificate copies equal the package files" << std::endl;
    }
    if (base) {
        std::string replay = pjoin(P.old, "review-recovery/coordinator-replay-2/checks");
        const std::pair<std::string, long> groups[3] = {{util::join(stored, "canonical-small/proof"), 43}, {util::join(replay, "old"), 43}, {util::join(replay, "new"), 42}};
        for (const auto& g : groups) {
            std::vector<std::string> all, kept;
            rglob_files(g.first, "", all);
            for (const std::string& rel : all) {
                if (!ends_with(rel, ".verified.json")) continue;
                if (util::basename(g.first) == "new" && util::basename(rel) == "CC27_mid.verified.json") continue;
                kept.push_back(rel);
            }
            std::sort(kept.begin(), kept.end());
            check((long)kept.size() == g.second, g.first);
            for (const std::string& rel : kept) {
                std::string mine = util::join(*base, rel);
                check(js::equal(math_fields(read_bytes_json(mine)), math_fields(read_bytes_json(util::join(g.first, rel)))), util::join(g.first, rel));
            }
        }
        std::cout << "PASS 128 stored base receipts equal the fresh step-1 receipts" << std::endl;
    }
    uniform_controls();
    const js::Value &residual = fresh[0].second, &contacts = fresh[1].second, &anchor = fresh[2].second;
    js::Value layer_file = read_bytes_json(pjoin(P.root, LAYER));
    const js::Value& layer = layer_file.at("layer");
    {
        js::Value key = js::Value::array();
        for (int i = 0; i < 3; i++) key.push(js::Value::integer(0));
        check(js::equal(layer.at("status"), js::Value::str("PASS")) && js::equal(layer.at("key"), key), "triangle-floor layer is not the marked 000 layer");
    }
    std::vector<Q> weights = {fr_of(residual.at("a22").at(1L).at("bonus")), Q(3) * fr_of(contacts.at("anchor_001").at("bonus")),
                              fr_of(contacts.at("layers").at(0L).at("extra")),
                              fr_of(layer.at("extra")) - Q(3) * fr_of(contacts.at("layers").at(0L).at("extra"))};
    {
        bool ok = true;
        for (const Q& w : weights) ok = ok && w > Q(0);
        const js::Value& cw = census.at("weights");
        if (!cw.is_array()) throw py::TypeError("weights is not iterable");
        ok = ok && cw.arr.size() == weights.size();
        for (size_t i = 0; ok && i < weights.size(); i++) ok = weights[i] == fr_of(cw.arr[i]);
        check(ok, "payment coefficients differ from the census");
    }
    // os.chdir(SLACK / 'source') is implicit: every path in the C++ port is resolved against the source root
    Q credit22 = fr_of(anchor.at("global").at("credit22"));
    Q prefix22;
    {
        Joint joint;
        Evaluation e = joint.evaluate(credit22, Q(0));
        prefix22 = e.assembly.prefix_25.at(22);
    }
    {
        Joint joint;
        Evaluation e = joint.evaluate(credit22, Q(1, 100000));
        check(e.assembly.prefix_25.at(22) == prefix22, "prefix 22 changed with the a=23 credit");
    }
    Q tally = fr_of(anchor.at("a22").at("tally").at("credit"));
    auto pay = [&](long E, long W, long T) {
        return weights[0] * (Q(20 * E - W + T - 696)) + weights[1] * Q(E - 38) + weights[2] * Q(W) + weights[3] * Q(T);
    };
    check(fr_of(census.at("old_credit")) == tally && fr_of(census.at("new_credit")) == pay(61, 287, 13), "census credits differ from the recomputed payment");
    js::Value table = read_bytes_json(pjoin(P.prior, "d4/final.json"));
    Q entry = fr_of(table.at("prefix25").at(22L));
    check(entry == prefix22 - (pay(61, 287, 13) - tally), "prefix entry 22 does not follow from the slack floors");
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("D4_SLACK_FLOORS_PASS"));
    js::Value stages = js::Value::array();
    for (int i = 0; i < 3; i++) stages.push(js::Value::str(STAGE_KEYS[i][0]));
    out.set("stages", stages);
    out.set("prefix22_before_graph_payment", js::Value::str(prefix22.str()));
    out.set("anchor_tally_credit", js::Value::str(tally.str()));
    out.set("table_prefix22", js::Value::str(entry.str()));
    out.set("triangle_floor_replayed", js::Value::boolean(true));
    out.set("uniform_pair_floors", jint(3));
    out.set("uniform_triple_floors", jint(4));
    out.set("uniform_negative_controls", jint(7));
    out.set("base_receipts_compared", js::Value::boolean(base != nullptr));
    js::Value ws = js::Value::array();
    for (const Q& w : weights) ws.push(js::Value::str(w.str()));
    out.set("weights", ws);
    js::DumpOptions o;
    o.indent = 2;
    std::cout << js::dump(out, o) << std::endl;
    return 0;
}

}  // namespace d4s
