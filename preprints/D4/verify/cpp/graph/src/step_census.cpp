// Steps 07, 08 and 24: frontier.py, check_d4_census_rules.py, check_d4_enumeration.py.
#include <cstdlib>
#include <iostream>

#include "census.hpp"
#include "fsx.hpp"
#include "jx.hpp"
#include "paths.hpp"
#include "proc.hpp"
#include "steps.hpp"

namespace d4g {

size_t count_substr(const std::string& text, const std::string& needle) {
    size_t n = 0, pos = 0;
    if (needle.empty()) return text.size() + 1;
    while ((pos = text.find(needle, pos)) != std::string::npos) {
        ++n;
        pos += needle.size();
    }
    return n;
}

std::string replace_all(std::string text, const std::string& from, const std::string& to) {
    size_t pos = 0;
    while ((pos = text.find(from, pos)) != std::string::npos) {
        text.replace(pos, from.size(), to);
        pos += to.size();
    }
    return text;
}

js::Value frontier_audit() {
    const Paths& P = paths();
    Census c;
    c.load(true);

    Classification r = classify_transcript(c, nullptr);
    std::map<std::string, i64> expected;
    const js::Value& pc = c.proof.at("counts");
    for (size_t i = 0; i < pc.keys.size(); ++i)
        if (pc.keys[i] != "EW") expected[pc.keys[i]] = pc.vals[i].as_i64();
    py::require(r.counts == expected, "census counts differ from the receipt");
    py::Q least;
    bool first = true;
    for (const Survivor& s : r.survivors) {
        py::Q credit = s.price / c.scale;
        if (first || credit < least) least = credit;
        first = false;
    }
    py::require(!first && least == fraction_of(c.proof.at("new_credit")) && r.survivors.size() == 76, "survivors");
    js::Value recovery = read_json(util::join(P.prior, "recovery.json"));
    py::Q target = fraction_of(recovery.at("d4").at("price"));
    py::require(target < fraction_of(c.proof.at("target")), "target below the census target");
    js::Value rows = jv::arr();
    js::Value by_context = jv::obj();
    i64 at_target = 0;
    for (const Survivor& s : r.survivors) {
        py::Q credit = s.price / c.scale;
        if (credit == target) ++at_target;
        if (credit < target) {
            js::Value row = jv::obj();
            row.set("E", jv::i(s.e));
            row.set("W", jv::i(s.w));
            row.set("T", jv::i(s.t));
            row.set("degrees", jv::ints(s.seq));
            row.set("credit", jv::s(credit.str()));
            rows.push(row);
            std::string key = std::to_string(s.e) + "," + std::to_string(s.w) + "," + std::to_string(s.t);
            const js::Value* old = by_context.get(key);
            by_context.set(key, jv::i(old ? old->as_i64() + 1 : 1));
        }
    }
    js::Value out = jv::obj();
    out.set("status", jv::s("EXACT_REMAINING_V32_RELAXATION_CASES_NOT_GRAPH_REALIZATIONS"));
    out.set("target_price", jv::s(target.str()));
    out.set("cheaper_by_context", by_context);
    out.set("cheaper_rows", rows);
    out.set("at_target", jv::i(at_target));
    return out;
}

int step07(const std::vector<std::string>&) {
    std::cout << dumps2(frontier_audit()) << std::flush;
    return 0;
}

int step08(const std::vector<std::string>&) {
    const Paths& P = paths();
    std::set<std::string> keep = keep20();
    Census c;
    c.load(false);
    std::set<std::string> kinds(KINDS, KINDS + 49);
    py::require(kinds.size() == 49, "49 distinct rule kinds");
    for (const std::string& k : keep) py::require(kinds.count(k), "kept kind is not one of the 49 rule kinds");

    Classification result = classify_transcript(c, &keep);
    js::Value recovery = read_json(util::join(P.prior, "recovery.json"));
    py::Q target = fraction_of(recovery.at("d4").at("price")) * c.scale;
    std::set<std::tuple<i64, i64, i64, Degrees>> cheaper;
    i64 ties = 0;
    for (const Survivor& s : result.survivors) {
        if (s.price < target) cheaper.insert({s.e, s.w, s.t, s.seq});
        if (s.price == target) ++ties;
    }
    js::Value recon = read_json(util::join(P.G4, "reconstruction.json"));
    std::set<std::tuple<i64, i64, i64, Degrees>> expected;
    for (const js::Value& r : recon.at("cheaper_profiles").arr) {
        Degrees d;
        for (const js::Value& x : r.at("degrees").arr) d.push_back(x.as_i64());
        expected.insert({r.at("E").as_i64(), r.at("W").as_i64(), r.at("T").as_i64(), d});
    }
    py::require(expected.size() == 23, "23 expected profiles");
    py::require(cheaper == expected, "survivors below the target differ from reconstruction.json");
    py::require(ties == 5, "five ties");
    js::Value out = jv::obj();
    out.set("status", jv::s("D4_REDUCED_RULE_CENSUS_PASS"));
    out.set("rules_kept", jv::i((i64)keep.size()));
    out.set("rules_switched_off", jv::i(49 - (i64)keep.size()));
    out.set("survivors_below_target", jv::i((i64)cheaper.size()));
    out.set("ties_at_target", jv::i(ties));
    out.set("all_survivors_within_v32_cutoff", jv::i((i64)result.survivors.size()));
    std::cout << dumps2(out) << std::flush;
    return 0;
}

int step24(const std::vector<std::string>&) {
    const Paths& P = paths();
    const char* cxx_env = std::getenv("CXX");
    std::string compiler;
    if (cxx_env && *cxx_env) compiler = cxx_env;
    else for (const char* name : {"c++", "g++", "clang++"})
        if (!which(name).empty()) { compiler = name; break; }
    if (compiler.empty()) {
        std::cerr << "need a C++17 compiler: set CXX or put c++, g++ or clang++ on PATH\n";
        return 1;
    }
    Census c;
    c.load(false);
    const js::Value& proof = c.proof;
    py::require(proof.at("sha256").at("producer").as_str() == PRODUCER_SHA256, "producer digest");
    std::string degrees_cpp = util::join(P.fresh, "degrees22.cpp");
    py::require(util::sha256_file(degrees_cpp) == proof.at("sha256").at("native_source").as_str(), "degrees22.cpp digest");
    py::require(c.weights.size() == 4, "four weights");
    for (const py::Q& w : c.weights) py::require(w.is_integer() && w.sign() > 0, "weights are positive integers");
    py::require(c.cutoff.is_integer(), "cutoff is an integer");
    py::require(c.floors.at(22) == 61, "floor 22");

    TempDir scratch("d4enum");
    std::map<std::pair<i64, i64>, std::pair<i64, i64>> contexts;
    i64 ew = 0;
    std::string rows = build_rows(c, contexts, ew);
    util::write_file(util::join(scratch.path, "rows.txt"), rows);
    py::require(rows == util::read_file(util::join(P.fresh, "rows.txt")), "rebuilt rows.txt differs from the census");
    py::require(util::sha256_hex(rows) == proof.at("sha256").at("native_inputs").as_str(), "rows digest");
    py::require((i64)contexts.size() == proof.at("contexts").as_i64() && contexts.size() == 623, "623 contexts");
    py::require(ew == proof.at("counts").at("EW").as_i64(), "EW count");
    std::string binary = util::join(scratch.path, "degrees22");
    ProcResult cc = run_proc({compiler, "-std=c++17", "-O2", degrees_cpp, "-o", binary});
    if (cc.code != 0) throw py::RuntimeError("compiler failed: " + cc.err);
    ProcOptions opt;
    opt.stdin_path = util::join(scratch.path, "rows.txt");
    ProcResult run = run_proc({binary}, opt);
    if (run.code != 0) throw py::RuntimeError("degrees22 failed with exit " + std::to_string(run.code));
    py::require(run.out == util::read_file(util::join(P.fresh, "degree-transcript.txt")), "native transcript differs from the census");
    py::require(util::sha256_hex(run.out) == proof.at("sha256").at("native_transcript").as_str(), "transcript digest");
    // terminal = run.stdout.decode().splitlines()[-1]
    std::string body = run.out;
    while (!body.empty() && body.back() == '\n') body.pop_back();   // splitlines drops the final empty piece
    size_t nl = body.rfind('\n');
    std::string terminal = nl == std::string::npos ? body : body.substr(nl + 1);
    i64 lines = (i64)count_substr(run.out, "\n");
    js::Value out = jv::obj();
    out.set("status", jv::s("D4_NATIVE_ENUMERATION_REPRODUCED"));
    out.set("contexts", jv::i(623));
    out.set("EW_pairs", jv::i(proof.at("counts").at("EW").as_i64()));
    out.set("transcript_lines", jv::i(lines));
    out.set("terminal_line", jv::s(terminal));
    std::cout << dumps2(out) << std::flush;
    return 0;
}

}  // namespace d4g
