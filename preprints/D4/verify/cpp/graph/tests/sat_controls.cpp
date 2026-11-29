#include <csignal>
#include <cstdlib>
#include <iostream>
#include <sys/stat.h>

#include "fsx.hpp"
#include "proc.hpp"
#include "pyerr.hpp"
#include "sat.hpp"
#include "util.hpp"

namespace {
template <class Action>
void rejects(const std::string& reason, Action action) {
    try { action(); }
    catch (const py::Exception& error) {
        if (std::string(error.what()).find(reason) != std::string::npos) return;
        throw;
    }
    throw py::AssertionError("did not reject: " + reason);
}

void executable(const std::string& path, const std::string& body) {
    util::write_file(path, "#!/bin/sh\n" + body + "\n");
    py::require(chmod(path.c_str(), 0700) == 0);
}

void controls() {
    using namespace d4g;
    TempDir scratch("graph-sat-controls");
    std::string formula = scratch.path + "/formula", proof = scratch.path + "/proof";
    const std::string unsat = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
    util::write_file(formula, unsat);
    auto verifies = [&] { return check_refutation(formula, proof, 10); };
    auto real = solve_and_check(formula, proof, true, 10);
    py::require(real.drat_code == 0 && real.solver_code == 20 && !real.empty_clause);
    py::require(false_refutation_rejected(scratch.path));
    util::write_file(proof, "1 0\n");
    rejects("incomplete DRAT", verifies);
    util::write_file(proof, "1 0\n0");
    rejects("truncated DRAT", verifies);
    util::write_file(proof, "0\n");
    rejects("DRAT verification failed", verifies);
    std::string checker = scratch.path + "/checker";
    py::require(setenv("DRAT_TRIM", checker.c_str(), 1) == 0);
    executable(checker, "printf 'c trivial UNSAT\\ns VERIFIED\\n'; exit 1");
    rejects("DRAT verification failed: exit 1", verifies);
    py::require(!false_refutation_rejected(scratch.path));
    executable(checker, "exit 127");
    py::require(!false_refutation_rejected(scratch.path));
    executable(checker, "printf 's VERIFIED\\ns VERIFIED\\n'");
    rejects("DRAT verification failed: exit 0", verifies);
    executable(checker, "echo 's VERIFIED'; kill -TERM $$");
    rejects("did not exit normally", verifies);
    util::write_file(formula, "p cnf 2 3\n1 0\n0\n-2 0\n");
    auto direct = verifies();
    py::require(direct.empty_clause == 2 && direct.drat_code == -1 && direct.drat.empty());
    auto trivial = solve_and_check(formula, proof, true, 10);
    py::require(trivial.solver_code == 20 && trivial.empty_clause == 2 && trivial.drat_code == -1 && trivial.drat.empty());
    for (const std::string malformed : {"p cnf 1 1\n0\n1 0\n", "p cnf 1 2\n0\n2 0\n", "p cnf 1 2\n0\n1\n"}) {
        util::write_file(formula, malformed);
        rejects("CNF", verifies);
    }
    util::write_file(formula, "p cnf 2 3\n1 0\n1 -2 0\n2 0\n");
    const std::string solver = scratch.path + "/cadical";
    py::require(setenv("PATH", scratch.path.c_str(), 1) == 0);
    auto positive = [&] { return solve_and_check(formula, proof, false, 10); };
    auto model = [&](const std::string& data, int code = 10) {
        executable(solver, "printf 's SATISFIABLE\\n" + data + "\\n'; exit " + std::to_string(code));
    };
    model("v 1\\nv 2 0");
    py::require(positive().model == std::vector<int>({1, 2}));
    model("v 1 2 0", 0); rejects("expected SAT, exit 10", positive);
    model("v 1 0"); rejects("incomplete SAT model", positive);
    model("v 1 -1 0"); rejects("repeated model variable", positive);
    model("v 1 1 0"); rejects("repeated model variable", positive);
    model("v 1 3 0"); rejects("out of range", positive);
    model("v 1 -2 0"); rejects("falsifies a clause", positive);
    model("v 1 2"); rejects("missing model terminator", positive);
    model("v 1 2 0 1"); rejects("after terminator", positive);
    model("v 1 2x 0"); rejects("invalid DIMACS integer", positive);
    executable(solver, "echo 's UNSATISFIABLE'; exit 10");
    rejects("expected UNSAT, exit 20", [&] { solve_and_check(formula, proof, true, 10); });
    py::require(std::signal(SIGCHLD, SIG_IGN) != SIG_ERR);
    rejects("waitpid failed", [] { run_proc({"/bin/sh", "-c", "exit 0"}); });
}
}

int main() {
    try { controls(); }
    catch (const std::exception& error) { std::cerr << error.what() << '\n'; return 1; }
    std::cout << "GRAPH_SAT_CONTROLS_PASS\n";
}
