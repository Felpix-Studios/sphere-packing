#include "census.hpp"

#include <algorithm>
#include <memory>
#include <sstream>

#include "jx.hpp"
#include "paths.hpp"

namespace d4g {

const char* const KINDS[49] = {
    "anchor_clique", "induced_or_class", "unrestricted_q22_eleven_triangles", "E62_T11_freepart", "T14_W293_freepart",
    "T12_W282_all_profiles", "E62_T12_eight_fours", "T14_degree3", "T13_W288_easy", "T13_W288_typed",
    "T12_W283_all_profiles", "T13_W289_freepart", "T11_many_fours", "E61_T11_freepart", "T12_frontier",
    "T12_three_anchor_W286", "T12_K4_direct", "T12_next_frontier", "T13_K4_attachments", "unrestricted_q22_ten_triangles",
    "E61_T10_freepart", "K4_T11_T12_capacity", "T11_few_fives", "equality_clique_partition", "triangle_incidence_partition",
    "triangle_free_capacity", "triangle_isolated_capacity", "structural_rules_v2", "isolated_allocation", "k4_two_fives",
    "seeded_structural", "seeded_allocation", "T8_incidence_allocation", "T8_impossibility", "seeded_K4",
    "clique_attachment", "T9_freepart_cover", "T10_four_low", "T10_two_fours", "T9_two_anchor_strengthened",
    "T9_one_anchor", "T9_six_fours", "T10_degree3_clique", "forced_low_adjacency", "T9_W288_two_anchor",
    "T9_catalog_profiles", "seeded_W286_aggregate", "seeded_K4_attachment", "budget"};

// SHA-256 of graph22_v32_census.py as shipped until the Python was removed (see census.hpp).
const char* const PRODUCER_SHA256 = "681cdba20fc957edc88364c77de9317ee732dd67ee5fbb4dcfc0caa59bf38725";

std::set<std::string> keep20() {
    return {"anchor_clique", "induced_or_class", "budget", "unrestricted_q22_eleven_triangles",
            "E61_T11_freepart", "E62_T11_freepart", "E62_T12_eight_fours", "T12_K4_direct",
            "T12_W282_all_profiles", "T12_W283_all_profiles", "T12_frontier", "T12_next_frontier",
            "T12_three_anchor_W286", "T13_K4_attachments", "T13_W288_easy", "T13_W288_typed",
            "T13_W289_freepart", "T14_W293_freepart", "seeded_structural", "seeded_allocation"};
}

static std::vector<std::string> split_ws(const std::string& line) {   // str.split()
    std::vector<std::string> out;
    std::istringstream in(line);
    std::string tok;
    while (in >> tok) out.push_back(tok);
    return out;
}

static std::vector<std::string> split_lines(const std::string& text) {   // str.splitlines() for \n files
    std::vector<std::string> lines;
    size_t start = 0;
    while (start < text.size()) {
        size_t end = text.find('\n', start);
        if (end == std::string::npos) end = text.size();
        lines.push_back(text.substr(start, end - start));
        start = end + 1;
    }
    return lines;
}

static i64 parse_int(const std::string& tok) {   // int(token) for the transcript and rows files
    size_t used = 0;
    long long v;
    try {
        v = std::stoll(tok, &used);
    } catch (...) {
        throw py::ValueError("invalid literal for int(): '" + tok + "'");
    }
    if (used != tok.size()) throw py::ValueError("invalid literal for int(): '" + tok + "'");
    return v;
}

Census::Census() : table9(make_table("v9")), old(make_table("unseeded")) {}

py::Q Census::score(i64 e, i64 w, i64 t) const {
    // sum(c * x for c, x in zip(weights, (20e - w + t - 696, e - 38, w, t)))
    py::Q s = weights[0] * py::Q((long)(20 * e - w + t - 696));
    s += weights[1] * py::Q((long)(e - 38));
    s += weights[2] * py::Q((long)w);
    s += weights[3] * py::Q((long)t);
    return s;
}

void Census::load(bool check_hashes) {
    const Paths& P = paths();
    proof = read_json(util::join(P.fresh, "result.json"));
    if (check_hashes) {
        const js::Value& h = proof.at("sha256");
        py::require(h.at("producer").as_str() == PRODUCER_SHA256, "producer digest");
        py::require(util::sha256_file(util::join(P.fresh, "rows.txt")) == h.at("native_inputs").as_str(), "rows digest");
        py::require(util::sha256_file(util::join(P.fresh, "degree-transcript.txt")) == h.at("native_transcript").as_str(),
                    "transcript digest");
    }
    contexts.clear();
    std::vector<std::string> lines = split_lines(util::read_file(util::join(P.fresh, "rows.txt")));
    for (size_t i = 1; i < lines.size(); ++i) {
        std::vector<std::string> tok = split_ws(lines[i]);
        if (tok.size() < 3) throw py::ValueError("not enough values to unpack");
        i64 e = parse_int(tok[0]), w = parse_int(tok[1]), upper = parse_int(tok[2]);
        contexts[{e, w}] = {std::max<i64>(0, 696 - 20 * e + w), upper};
    }
    if (check_hashes) py::require((i64)contexts.size() == proof.at("contexts").as_i64(), "context count");
    floors = hereditary();
    floors.resize(23);
    scale = q_of_big(proof.at("scale").is_int() ? proof.at("scale").num : proof.at("scale").as_str());
    weights.clear();
    for (const js::Value& w : proof.at("weights").arr) weights.push_back(fraction_of(w) * scale);
    if (check_hashes)
        for (const py::Q& w : weights) py::require(w.is_integer(), "weights are integers");
    cutoff = fraction_of(proof.at("target")) * scale;
}

namespace {

struct RuleEngine {
    const Census& c;
    StructuralRules structural_old, seeded_structural;
    IsolatedCapacityRule allocation_old, seeded_allocation;
    CliqueAttachmentRule attachment;
    explicit RuleEngine(const Census& census)
        : c(census),
          structural_old(census.old, census.floors),
          seeded_structural(census.table9, census.floors),
          allocation_old(census.old, census.floors),
          seeded_allocation(census.table9, census.floors),
          attachment(census.table9, census.floors) {}

    // Evaluate rule number `index` of the chain (the `budget` rule, 48, is handled by the caller).
    bool fires(int index, i64 e, const Degrees& seq, i64 t, i64 lower, bool contradiction) const {
        switch (index) {
            case 0: return contradiction;
            case 1: return lower > t;
            case 2: return universal11(e, seq, t);
            case 3: return no62t11(e, seq, t);
            case 4: return w293t14(e, seq, t);
            case 5: return w282t12(e, seq, t);
            case 6: return e62t12eight(e, seq, t);
            case 7: return degree3t14(e, seq, t);
            case 8: return easy288t13(e, seq, t);
            case 9: return typed288t13(e, seq, t);
            case 10: return w283t12(e, seq, t);
            case 11: return w289t13(e, seq, t);
            case 12: return many4(e, seq, t);
            case 13: return no61t11(e, seq, t);
            case 14: return frontier12(e, seq, t);
            case 15: return three12(e, seq, t);
            case 16: return direct12(e, seq, t);
            case 17: return next12(e, seq, t);
            case 18: return four13(e, seq, t);
            case 19: return universal10(e, seq, t);
            case 20: return no61t10(e, seq, t);
            case 21: return k4next(e, seq, t);
            case 22: return few5(e, seq, t);
            case 23: return equality_clique_contradiction(c.table9, e, seq, t, c.floors);   // amplified is True
            case 24: return new_rule(e, seq, t);
            case 25: return free_rule(e, seq, t);
            case 26: return isolated_rule(e, seq, t);
            case 27: return structural_old.exclusion(e, seq, t);
            case 28: return allocation_old.exclusion(e, seq, t);
            case 29: return two_fives(e, seq, t);
            case 30: return seeded_structural.exclusion(e, seq, t);
            case 31: return seeded_allocation.exclusion(e, seq, t);
            case 32: return t8(e, seq, t);
            case 33: return no_t8(e, seq, t);
            case 34: return k4_seed(e, seq, t);
            case 35: return attachment.exclusion(e, seq, t);
            case 36: return t9free(e, seq, t);
            case 37: return fourlow(e, seq, t);
            case 38: return twofours(e, seq, t);
            case 39: return t9two(e, seq, t);
            case 40: return t9one(e, seq, t);
            case 41: return t9six(e, seq, t);
            case 42: return t10clique(e, seq, t);
            case 43: return forcedlow(e, seq, t);
            case 44: return two288(e, seq, t);
            case 45: return catalog_profiles(e, seq, t);
            case 46: return aggregate286(e, seq, t);
            case 47: return newk4(e, seq, t);
        }
        throw py::IndexError("rule index");
    }
};

}  // namespace

std::string predicate_bits(const Census& c, i64 e, const Degrees& seq, i64 t) {
    static std::map<const Census*, std::unique_ptr<RuleEngine>> engines;
    auto it = engines.find(&c);
    if (it == engines.end()) it = engines.emplace(&c, std::make_unique<RuleEngine>(c)).first;
    std::string bits;
    for (int k = 2; k < 48; ++k) bits += it->second->fires(k, e, seq, t, 0, false) ? '1' : '0';
    return bits;
}

namespace {

// The label of the rule that fires first for one (profile, t) with `on[k]` marking the rules that are
// switched on (the chain of graph22_v32_census.py, the budget test and the `survives` branch).
std::string kind_label(const Census& c, const RuleEngine& engine, std::map<std::pair<i64, i64>, Options>& opts_cache,
                       const bool* on, i64 e, i64 w, const Degrees& seq, i64 t, i64 lower, bool contradiction) {
    int kind = -1;
    for (int k = 0; k < 48 && kind < 0; ++k)
        if (on[k] && engine.fires(k, e, seq, t, lower, contradiction)) kind = k;
    if (kind >= 0) return KINDS[kind];
    auto key = std::make_pair(e, t);
    auto oit = opts_cache.find(key);
    if (oit == opts_cache.end()) oit = opts_cache.emplace(key, c.table9.options(N22, 5, e, t)).first;
    const Options& o = oit->second;
    auto find = [&](i64 d) -> const Option* {
        for (const auto& [deg, opt] : o)
            if (deg == d) return &opt;
        return nullptr;
    };
    bool bad = false;
    for (i64 d : seq)
        if (!find(d)) bad = true;
    if (!bad) {
        i64 s0 = 0, s1 = 0, s2 = 0;
        for (i64 d : seq) {
            const Option* op = find(d);
            s0 += op->removed;
            s1 += std::max(op->minimum, c.floors.at(N22 - 1 - d));
            s2 += op->through;
        }
        bad = s0 > (N22 - 3) * t || s1 > (N22 - 2) * e - 2 * w + 3 * t || s2 > 3 * t;
    }
    if (bad && on[48]) return "budget";   // the budget rule is `if cond: kind = 'budget'`
    return "survives";                    // switched off: `if False:` falls to the else branch
}

void rules_on(const std::set<std::string>* keep, bool* on) {
    for (int k = 0; k < 49; ++k) on[k] = !keep || keep->count(KINDS[k]);
}

// lower bound and anchor contradiction of one profile (amplified is True)
void profile_bounds(const Census& c, i64 e, const Degrees& seq, i64& lower, bool& contradiction) {
    lower = std::max(induced_triangle_bound(c.table9, e, seq, c.floors),
                     triangle_bound(e, seq, c.floors.at(N22 - 2), c.floors.at(N22 - 3)));
    lower = std::max(lower, deletion_amplified_bound(c.table9, e, seq, c.floors));
    contradiction = anchor_clique_contradiction(e, seq, c.floors);
}

}  // namespace

std::string classify_one(const Census& c, i64 e, const Degrees& seq, i64 t, const std::set<std::string>* keep) {
    static std::map<const Census*, std::unique_ptr<RuleEngine>> engines;
    static std::map<const Census*, std::map<std::pair<i64, i64>, Options>> caches;
    auto it = engines.find(&c);
    if (it == engines.end()) it = engines.emplace(&c, std::make_unique<RuleEngine>(c)).first;
    bool on[49];
    rules_on(keep, on);
    i64 lower = 0, w = 0;
    bool contradiction = false;
    profile_bounds(c, e, seq, lower, contradiction);
    for (i64 d : seq) w += comb(d, 2);
    return kind_label(c, *it->second, caches[&c], on, e, w, seq, t, lower, contradiction);
}

Classification classify_transcript(const Census& c, const std::set<std::string>* keep) {
    const Paths& P = paths();
    RuleEngine engine(c);
    Classification out;
    bool on[49];
    rules_on(keep, on);
    std::map<std::pair<i64, i64>, Options> opts_cache;
    std::vector<std::string> lines = split_lines(util::read_file(util::join(P.fresh, "degree-transcript.txt")));
    bool have_terminal = false;
    std::vector<i64> terminal;
    for (const std::string& line : lines) {
        std::vector<std::string> tok = split_ws(line);
        if (tok.empty()) throw py::ValueError("not enough values to unpack (expected at least 1, got 0)");
        std::vector<i64> v;
        for (size_t i = 1; i < tok.size(); ++i) v.push_back(parse_int(tok[i]));
        py::require(!have_terminal, "line after the terminal record");
        if (tok[0] == "DONE") {
            terminal = v;
            have_terminal = true;
            continue;
        }
        py::require(tok[0] == "P" && (int)v.size() == N22 + 3, "profile record");
        i64 e = v[0], w = v[1], high = v[2];
        Degrees seq(v.begin() + 3, v.end());
        auto cit = c.contexts.find({e, w});
        if (cit == c.contexts.end()) throw py::KeyError("context");
        i64 low = cit->second.first, upper = cit->second.second;
        i64 sum_comb = 0;
        for (i64 d : seq) sum_comb += comb(d, 2);
        py::require(upper == high && std::is_sorted(seq.begin(), seq.end(), std::greater<i64>()) && sum(seq) == 2 * e &&
                        sum_comb == w,
                    "profile consistency");
        ++out.counts["profiles"];
        i64 lower = 0;
        bool contradiction = false;
        profile_bounds(c, e, seq, lower, contradiction);
        for (i64 t = low; t <= upper; ++t) {
            py::Q price = c.score(e, w, t);
            py::require(price <= c.cutoff && 696 <= 20 * e - w + t && 20 * e - w + t <= comb(N22, 3), "price window");
            std::string label = kind_label(c, engine, opts_cache, on, e, w, seq, t, lower, contradiction);
            ++out.counts[label];
            if (label == "survives") out.survivors.push_back({e, w, t, seq, price});
            out.cases.push_back({e, w, t, seq, label, price});
        }
    }
    py::require(have_terminal, "terminal record");
    i64 profiles = out.counts["profiles"];
    py::require(terminal.size() == 4 && terminal[0] == (i64)c.contexts.size() && terminal[3] == profiles &&
                    terminal[1] == terminal[2] + terminal[3],
                "terminal record");
    return out;
}

std::string build_rows(const Census& c, std::map<std::pair<i64, i64>, std::pair<i64, i64>>& contexts, i64& ew_count) {
    // The context generation of graph22_v32_census.py (check_d4_enumeration.py runs that text).
    const i64 N = N22;
    const std::vector<i64>& floors = c.floors;
    py::require(c.weights.size() == 4);
    py::Q mark = c.weights[0], mixed = c.weights[1], wedge = c.weights[2], triangle = c.weights[3];
    (void)wedge;
    auto wcap = [&](i64 e) {
        i64 remaining = 2 * e, cap = N - 1, maximum = 0;
        for (i64 k = 1; k <= N; ++k) {
            cap = std::min(cap, floordiv(e + comb(k, 2) - floors.at(N - k), k));
            i64 chosen = std::min(remaining, cap);
            maximum += comb(chosen, 2);
            remaining -= chosen;
        }
        py::require(remaining == 0);
        i64 top = std::min(N - 1, e - floors.at(N - 1));
        for (i64 split = 0; split < top; ++split) {
            i64 linear = top + 2 * split + 1;
            i64 constant = -top * (2 * split + 1) - split * (split + 1) - linear - 1;
            i64 inverse = top * split * (split + 1) - constant;
            bool ok = inverse >= 0;
            for (i64 d = 0; d <= top && ok; ++d) ok = (d + 1) * (constant + linear * d - d * (d - 1)) + inverse >= 0;
            py::require(ok);
            maximum = std::min(maximum, floordiv(N * constant + 2 * e * linear + 5 * inverse, 2));
        }
        return std::make_pair(top, maximum);
    };
    std::string text;
    for (size_t i = 0; i < floors.size(); ++i) text += (i ? " " : "") + std::to_string(floors[i]);
    text += "\n";
    ew_count = 0;
    contexts.clear();
    py::Q mark_triangle = mark + triangle;
    for (i64 e = floors.at(N); e <= comb(N, 2); ++e) {
        if (py::Q((long)(e - 38)) * mixed > c.cutoff) continue;
        auto [top, maxw] = wcap(e);
        for (i64 w = balanced(2 * e, N, 2); w <= maxw; ++w) {
            ++ew_count;
            i64 low = std::max<i64>(0, 696 - 20 * e + w);
            py::Q bound = floordiv_q(c.cutoff - c.score(e, w, 0), mark_triangle);
            py::Q upper_q = bound;
            i64 a = floordiv(w, 3), b = comb(N, 3) - 20 * e + w;
            i64 upper;
            if (py::Q((long)std::min(a, b)) <= upper_q) upper = std::min(a, b);
            else if (q_fits_i64(upper_q)) upper = q_to_i64(upper_q);
            else upper = INT64_MIN;   // hugely negative bound: low > upper, the context is skipped
            if (low > upper) continue;
            Options all = c.table9.options(N, 5, e, upper);
            std::vector<std::pair<i64, Option>> opts;
            for (const auto& [k, v] : all)
                if (k <= top) opts.push_back({k, Option{v.removed, std::max(v.minimum, floors.at(N - 1 - k)), v.through}});
            i64 budget[3] = {(N - 3) * upper, (N - 2) * e - 2 * w + 3 * upper, 3 * upper};
            bool skip = false;
            for (int j = 0; j < 3 && !skip; ++j) {
                std::vector<std::pair<i64, i64>> pts;
                for (const auto& [k, v] : opts) pts.push_back({k, j == 0 ? v.removed : j == 1 ? v.minimum : v.through});
                if (mincost(pts, N, 2 * e) > budget[j]) skip = true;
            }
            if (skip) continue;
            contexts[{e, w}] = {low, upper};
            std::vector<i64> line = {e, w, upper, top};
            for (i64 d = 0; d <= top; ++d) {
                const Option* o = nullptr;
                for (const auto& [k, v] : opts)
                    if (k == d) o = &v;
                if (o) { line.push_back(o->removed); line.push_back(o->minimum); line.push_back(o->through); }
                else { line.push_back(-1); line.push_back(-1); line.push_back(-1); }
            }
            for (size_t i = 0; i < line.size(); ++i) text += (i ? " " : "") + std::to_string(line[i]);
            text += "\n";
        }
    }
    return text;
}

}  // namespace d4g
