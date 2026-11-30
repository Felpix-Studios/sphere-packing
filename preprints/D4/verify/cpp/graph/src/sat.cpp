#include "sat.hpp"

#include <lzma.h>
#include <sys/stat.h>

#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>

#include "fsx.hpp"
#include "jx.hpp"
#include "proc.hpp"
#include "pyfloat.hpp"
#include "seed_claims.hpp"
#include "steps.hpp"

namespace d4g {

std::vector<std::string> splitlines(const std::string& text) {
    std::vector<std::string> lines;
    std::string cur;
    for (size_t i = 0; i < text.size(); ++i) {
        char c = text[i];
        if (c == '\r' && i + 1 < text.size() && text[i + 1] == '\n') {
            lines.push_back(cur);
            cur.clear();
            ++i;
        } else if (c == '\n' || c == '\r' || c == '\v' || c == '\f' || c == '\x1c' || c == '\x1d' || c == '\x1e') {
            lines.push_back(cur);
            cur.clear();
        } else {
            cur += c;
        }
    }
    if (!cur.empty()) lines.push_back(cur);
    return lines;
}

int seqcounter_atmost(const std::vector<int>& lits, int bound, int top_id, std::vector<Clause>& out) {
    // The banded sequential counter of pysat's cardenc: (n - k) blocks of k steps; r(i, j) means that among the
    // first i literals at least j are true, kept only for 0 <= i - j <= n - k - 1. Variables are numbered at first use.
    int n = (int)lits.size(), k = bound;
    // pysat special-cases bound >= n - 1 (a single clause or none); the checkers never reach it (n >= 84, bound <= 10).
    if (k < 1 || n - k < 2) throw py::ValueError("seqcounter: bound out of the supported range");
    const long long cells = 1LL * k * (n - k);
    if (top_id < 0 || cells > std::numeric_limits<int>::max() - top_id)
        throw py::ValueError("seqcounter: variable ID overflow");
    std::vector<int> id(cells);
    int next = top_id;
    auto R = [&](int i, int j) {
        int& slot = id[(i - j) * k + j - 1];
        if (!slot) slot = ++next;
        return slot;
    };
    auto x = [&](int i) { return lits[i - 1]; };
    for (int b = 0; b < n - k; ++b) {
        for (int s = 0; s < k; ++s) {
            int i = b + 1 + s;
            if (s == 0) {
                int r = R(i, 1);
                out.push_back({-x(i), r});
            } else {
                int prev = R(i - 1, s), r = R(i, s + 1);
                out.push_back({-x(i), -prev, r});
            }
            if (b < n - k - 1) {
                int a = R(i, s + 1), c = R(i + 1, s + 1);
                out.push_back({-a, c});
            }
        }
        int last = R(b + k, k);
        out.push_back({-x(b + k + 1), -last});
    }
    return next;
}

std::string dimacs_text(int nv, const std::vector<Clause>& clauses) {
    std::string text = "p cnf " + std::to_string(nv) + " " + std::to_string(clauses.size()) + "\n";
    for (const Clause& c : clauses) {
        for (int lit : c) {
            char buffer[32];
            char* end = std::to_chars(buffer, buffer + sizeof(buffer) - 1, lit).ptr;
            *end++ = ' ';
            text.append(buffer, end);
        }
        text += "0\n";
    }
    return text;
}

std::string seed_cnf_text(int n, int a, int q) {
    const long long pairs = 1LL * n * (static_cast<long long>(n) - 1) / 2;
    if (n < 0 || pairs > std::numeric_limits<int>::max() || a < 0 || a == std::numeric_limits<int>::max())
        throw py::ValueError("seed: unsupported dimensions");
    int count = static_cast<int>(pairs);
    auto fresh = [&]() {
        if (count == std::numeric_limits<int>::max()) throw py::ValueError("seed: variable ID overflow");
        return ++count;
    };
    auto e = [n](int i, int j) {
        if (i > j) std::swap(i, j);
        return static_cast<int>(1LL * i * (2LL * n - i - 1) / 2 + j - i);
    };
    std::vector<Clause> clauses;
    // for group in combinations(range(n), a + 1): [edge[pair] for pair in combinations(group, 2)]
    {
        int g = a + 1;
        std::vector<int> idx(g);
        for (int i = 0; i < g; ++i) idx[i] = i;
        while (g <= n) {
            Clause c;
            c.reserve(static_cast<size_t>(g) * (g - 1) / 2);
            for (int p = 0; p < g; ++p)
                for (int r = p + 1; r < g; ++r) c.push_back(e(idx[p], idx[r]));
            clauses.push_back(std::move(c));
            int i = g - 1;
            while (i >= 0 && idx[i] == n - g + i) --i;
            if (i < 0) break;
            ++idx[i];
            for (int j = i + 1; j < g; ++j) idx[j] = idx[j - 1] + 1;
        }
    }
    std::vector<int> triangles;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int k = j + 1; k < n; ++k) {
                int t = fresh();
                triangles.push_back(t);
                clauses.push_back({-e(i, j), -e(i, k), -e(j, k), t});
            }
    for (int i = 0; i < n - 1; ++i) {
        int previous = 0;   // None
        for (int k = 0; k < n; ++k) {
            if (k == i || k == i + 1) continue;
            int x = e(i, k), y = e(i + 1, k);
            Clause prefix;
            if (previous) prefix.push_back(-previous);
            auto with = [&](std::initializer_list<int> tail) {
                Clause c = prefix;
                c.insert(c.end(), tail.begin(), tail.end());
                return c;
            };
            clauses.push_back(with({-x, y}));
            int equal = fresh();
            if (previous) clauses.push_back({-equal, previous});
            clauses.push_back({-equal, -x, y});
            clauses.push_back({-equal, x, -y});
            clauses.push_back(with({x, y, equal}));
            clauses.push_back(with({-x, -y, equal}));
            previous = equal;
        }
    }
    int nv = seqcounter_atmost(triangles, q - 1, count, clauses);
    return dimacs_text(std::max(count, nv), clauses);
}

std::string drat_trim_path() {
    const char* env = std::getenv("DRAT_TRIM");
    std::string p = (env && *env) ? env : which("drat-trim");
    return util::is_file(p) ? p : "";
}

std::string cadical_path() { return which("cadical"); }

static int integer_token(const std::string& token) {
    int value = 0;
    auto end = token.data() + token.size();
    auto parsed = std::from_chars(token.data(), end, value);
    py::require(parsed.ec == std::errc{} && parsed.ptr == end, "invalid DIMACS integer");
    return value;
}

static int audit_formula(const std::string& formula, const std::vector<int>* model) {
    std::istringstream input(formula);
    std::string problem, format, vars, count, token;
    py::require(bool(input >> problem >> format >> vars >> count) && problem == "p" && format == "cnf", "invalid CNF header");
    int variables = integer_token(vars), clauses = integer_token(count);
    py::require(variables >= 0 && clauses >= 0, "negative CNF dimensions");
    std::vector<int> assignment;
    if (model) {
        py::require(model->size() == size_t(variables), "incomplete SAT model");
        assignment.resize(size_t(variables) + 1);
        for (int literal : *model) {
            py::require(literal && literal >= -variables && literal <= variables, "model literal out of range");
            int& slot = assignment[std::abs(literal)];
            py::require(!slot, "repeated model variable");
            slot = literal;
        }
    }
    int completed = 0, empty_clause = 0;
    bool has_literal = false, satisfied = false;
    while (input >> token) {
        py::require(completed < clauses, "extra CNF data");
        int literal = integer_token(token);
        py::require(literal >= -variables && literal <= variables, "CNF literal out of range");
        if (literal) {
            has_literal = true;
            if (model && assignment[std::abs(literal)] == literal) satisfied = true;
        } else {
            ++completed;
            if (!has_literal && !empty_clause) empty_clause = completed;
            py::require(!model || satisfied, "SAT model falsifies a clause");
            satisfied = has_literal = false;
        }
    }
    py::require(input.eof() && !input.bad() && completed == clauses && !has_literal, "incomplete CNF");
    return empty_clause;
}

static std::vector<std::string> status_lines(const std::string& output) {
    std::vector<std::string> lines;
    for (const auto& line : splitlines(output))
        if (line.compare(0, 2, "s ") == 0) lines.push_back(line);
    return lines;
}

SolveResult check_refutation(const std::string& formula, const std::string& proof, int drat_limit) {
    SolveResult R;
    const std::string text = util::read_file(formula);
    if (text.find("\n0\n") != std::string::npos) R.empty_clause = audit_formula(text, nullptr);
    if (R.empty_clause) return R;
    struct stat st;
    py::require(stat(proof.c_str(), &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0, "missing or empty DRAT proof");
    R.proof_bytes = size_t(st.st_size);
    std::ifstream stream(proof);
    std::string record;
    bool derives_empty = false;
    while (std::getline(stream, record)) {
        py::require(!stream.eof() && (record == "0" || (record.size() > 2 && record.compare(record.size()-2, 2, " 0") == 0)), "truncated DRAT record");
        if (record == "0") derives_empty = true;
    }
    py::require(stream.eof() && !stream.bad() && derives_empty, "incomplete DRAT proof");
    std::string drat = drat_trim_path();
    if (drat.empty()) throw py::RuntimeError("drat-trim not found: set DRAT_TRIM or put drat-trim on PATH");
    ProcResult checked = run_proc({drat, formula, proof, "-t", std::to_string(drat_limit)});
    R.drat_code = checked.code;
    R.drat = status_lines(checked.out);
    py::require(R.drat_code == 0 && R.drat == std::vector<std::string>{"s VERIFIED"}, "DRAT verification failed: exit " + std::to_string(R.drat_code) + " " + checked.out);
    return R;
}

SolveResult solve_and_check(const std::string& formula, const std::string& proof, bool check, int drat_limit) {
    SolveResult R;
    std::string cadical = cadical_path();
    if (cadical.empty()) throw py::RuntimeError("cadical not found on PATH");
    util::remove_file(proof, true);
    ProcResult solved = run_proc({cadical, "-q", "--no-binary", formula, proof});
    const auto verdict = status_lines(solved.out);
    if (check) {
        py::require(solved.code == 20 && verdict == std::vector<std::string>{"s UNSATISFIABLE"}, "expected UNSAT, exit 20");
        R = check_refutation(formula, proof, drat_limit);
    } else {
        py::require(solved.code == 10 && verdict == std::vector<std::string>{"s SATISFIABLE"}, "expected SAT, exit 10");
        bool terminated = false;
        for (const auto& line : splitlines(solved.out)) {
            if (line.compare(0, 2, "v ") != 0) continue;
            py::require(!terminated, "model data after terminator");
            std::istringstream literals(line.substr(2));
            std::string token;
            while (literals >> token) {
                py::require(!terminated, "model data after terminator");
                int literal = integer_token(token);
                if (literal) R.model.push_back(literal);
                else terminated = true;
            }
        }
        py::require(terminated, "missing model terminator");
        audit_formula(util::read_file(formula), &R.model);
    }
    R.solver_code = solved.code;
    R.verdict = verdict;
    return R;
}

void record_sat_evidence(js::Value& row, const SolveResult& result) {
    row.set("solver_exit", jv::i(result.solver_code));
    row.set("solver_verdict", jv::s(result.verdict.at(0)));
    row.set("proof_method", jv::s(result.solver_code == 10 ? "checked SAT assignment" : result.empty_clause ? "input empty clause" : "drat-trim"));
    row.set("drat_exit", result.drat_code < 0 ? jv::null() : jv::i(result.drat_code));
    row.set("drat_verdict", result.drat.empty() ? jv::null() : jv::s(result.drat.at(0)));
    if (result.empty_clause) row.set("empty_clause_1based", jv::i(result.empty_clause));
}

std::string xz_decompress(const std::string& data) {
    uint64_t memlimit = UINT64_MAX;
    size_t in_pos = 0;
    std::string out;
    size_t capacity = std::max<size_t>(data.size() * 8, 1 << 20);
    while (true) {
        out.resize(capacity);
        size_t out_pos = 0;
        in_pos = 0;
        uint64_t limit = memlimit;
        lzma_ret r = lzma_stream_buffer_decode(&limit, 0, nullptr, (const uint8_t*)data.data(), &in_pos, data.size(), (uint8_t*)&out[0], &out_pos, out.size());
        if (r == LZMA_OK) {
            if (in_pos != data.size()) throw py::ValueError("xz: trailing data");
            out.resize(out_pos);
            return out;
        }
        if (r == LZMA_BUF_ERROR) {   // output buffer too small (the positions are not updated on failure); truncated input is LZMA_DATA_ERROR
            capacity *= 2;
            if (capacity > (size_t)4 << 30) throw py::ValueError("xz: output too large");
            continue;
        }
        throw py::ValueError("xz: compressed data is corrupt (code " + std::to_string((int)r) + ")");
    }
}

bool false_refutation_rejected(const std::string& scratch) {
    std::string sat = util::join(scratch, "control_sat.cnf"), fake = util::join(scratch, "control_fake.drat");
    util::write_file(sat, "p cnf 1 1\n1 0\n");
    util::write_file(fake, "0\n");
    std::string drat = drat_trim_path();
    if (drat.empty()) throw py::RuntimeError("drat-trim not found: set DRAT_TRIM or put drat-trim on PATH");
    ProcResult r = run_proc({drat, sat, fake});
    return r.code == 1 && status_lines(r.out) == std::vector<std::string>{"s NOT VERIFIED"};
}

// ---------------------------------------------------------------------------------------
// step 21: check_d4_seeds.py

namespace {

std::vector<std::string> split_commas(const std::string& s) {
    std::vector<std::string> parts;
    size_t start = 0;
    while (true) {
        size_t end = s.find(',', start);
        parts.push_back(s.substr(start, end == std::string::npos ? std::string::npos : end - start));
        if (end == std::string::npos) break;
        start = end + 1;
    }
    return parts;
}

int parse_claim_int(const std::string& t) {   // int(token)
    size_t used = 0;
    long v;
    try {
        v = std::stol(t, &used);
    } catch (...) {
        throw py::ValueError("invalid literal for int(): '" + t + "'");
    }
    if (used != t.size()) throw py::ValueError("invalid literal for int(): '" + t + "'");
    return (int)v;
}

js::Value lines_json(const std::vector<std::string>& v) {
    js::Value a = jv::arr();
    for (const std::string& s : v) a.push(jv::s(s));
    return a;
}

}  // namespace

int step21(const std::vector<std::string>& args) {
    if (drat_trim_path().empty()) {
        std::cerr << "drat-trim not found: set DRAT_TRIM or put drat-trim on PATH\n";
        return 1;
    }
    std::vector<js::Value> rows;
    {
        TempDir base("d4seeds");
        if (!false_refutation_rejected(base.path)) throw py::AssertionError("drat-trim accepted a false refutation");
        std::vector<std::string> specs = args;
        if (specs.empty()) specs.assign(DEFAULT_SEED_CLAIMS, DEFAULT_SEED_CLAIMS + 15);
        for (const std::string& spec : specs) {
            std::vector<std::string> parts = split_commas(spec);
            if (parts.size() < 3) throw py::ValueError("not enough values to unpack (expected 3, got " + std::to_string(parts.size()) + ")");
            int n = parse_claim_int(parts[0]), a = parse_claim_int(parts[1]), q = parse_claim_int(parts[2]);
            bool expect_sat = parts.size() > 3 && parts[3] == "sat";
            std::string stem = "q" + std::to_string(n) + "_" + std::to_string(a) + "_" + std::to_string(q);
            std::string cnf = util::join(base.path, stem + ".cnf"), proof = util::join(base.path, stem + ".drat");
            util::write_file(cnf, seed_cnf_text(n, a, q));
            double start = util::now();
            SolveResult r = expect_sat ? solve_and_check(cnf, proof, false, 20000) : stream_seed_unsat(cnf, base.path, 20000);
            if (expect_sat) util::remove_file(proof);
            js::Value row = jv::obj();
            row.set("claim", jv::s(spec));
            record_sat_evidence(row, r);
            if (!expect_sat) row.set("proof_transport", jv::s("validated binary DRAT stream"));
            row.set("role", jv::s(expect_sat ? "positive control" : "UNSAT refutation"));
            if (expect_sat) {
                js::Value assignment = jv::arr();
                for (int literal : r.model) assignment.push(jv::i(literal));
                row.set("assignment", assignment);
            }
            row.set("ok", jv::b(true));
            row.set("solver", lines_json(r.verdict));
            row.set("drat", r.drat.empty() ? jv::null() : lines_json(r.drat));
            double secs = util::now() - start;
            row.set("seconds", js::Value::real(std::round(secs * 10.0) / 10.0));
            rows.push_back(row);
        }
    }
    bool all_ok = true;
    for (const js::Value& row : rows) {
        std::cout << js::dump(row) << "\n" << std::flush;
        all_ok = all_ok && row.at("ok").b;
    }
    py::require(all_ok);
    std::cout << "{\"status\": \"D4_SEED_RECHECK_PASS\", \"claims\": " << rows.size() << "}\n" << std::flush;
    return 0;
}

}  // namespace d4g
