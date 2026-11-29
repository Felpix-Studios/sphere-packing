// SAT helpers of the D4 graph steps: DIMACS writers (python-sat seqcounter cardinality, the producer's
// hand-written CNF class), cadical and drat-trim runs.
#pragma once
#include <string>
#include <vector>

#include "json.hpp"

namespace d4g {

using Clause = std::vector<int>;

// str.splitlines() for the ASCII separators that solver output can contain
std::vector<std::string> splitlines(const std::string& text);

// pysat.card.CardEnc.atmost(lits, bound, top_id, EncType.seqcounter): appends the clauses to `out` and returns
// the number of variables (nv) of the encoding.
int seqcounter_atmost(const std::vector<int>& lits, int bound, int top_id, std::vector<Clause>& out);

// "p cnf V C\n" followed by one line per clause: ' '.join(map(str, clause)) + ' 0\n'
std::string dimacs_text(int nv, const std::vector<Clause>& clauses);

// check_d4_seeds.write_cnf(n, a, q) as text
std::string seed_cnf_text(int n, int a, int q);

// Paths of the two solvers as the Python scripts resolve them: DRAT_TRIM or PATH (empty when not found), cadical on PATH.
std::string drat_trim_path();
std::string cadical_path();

struct SolveResult {
    std::vector<std::string> verdict;       // the lines of cadical's stdout that start with 's '
    std::vector<std::string> drat;          // the lines of drat-trim's stdout that start with 's '
    int drat_code = -1;
    int solver_code = -1;
    int empty_clause = 0;
    std::vector<int> model;
    size_t proof_bytes = 0;
};

// A checked empty input clause or an exit-zero verification of a complete fresh proof.
SolveResult check_refutation(const std::string& formula, const std::string& proof, int drat_limit);
void record_sat_evidence(js::Value& row, const SolveResult& result);
SolveResult stream_seed_unsat(const std::string& formula, const std::string& scratch, int limit);

// Expect UNSAT with a refutation when check is true, otherwise SAT with a complete checked model.
SolveResult solve_and_check(const std::string& formula, const std::string& proof, bool check, int drat_limit);

// lzma.decompress for one .xz stream (throws on any error or trailing garbage)
std::string xz_decompress(const std::string& data);

// the false-refutation control: drat-trim must reject the empty proof of the satisfiable formula `p cnf 1 1 / 1 0`.
bool false_refutation_rejected(const std::string& scratch);

// step 21: check_d4_seeds.py
int step21(const std::vector<std::string>& args);

}  // namespace d4g
