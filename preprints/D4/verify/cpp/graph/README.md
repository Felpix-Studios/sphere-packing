# D4 graph steps in C++ (steps 6 to 25)

`bin/d4graph stepNN` is the C++ implementation of steps 6 to 25. It was ported from Python checkers that earlier versions of the package shipped and that were removed on 29 November 2026. Each step is one process. It prints what the Python printed and exits 0 only when every check passes. The program finds the package folder as the first ancestor of the binary that holds `verify/graph`. The main [README](../../../README.md) explains how the C++ and the removed Python relate.

| Step | Ported from (a Python file that earlier versions shipped) | C++ source |
|---|---|---|
| 06 | `D4/reconstruct.py` | `step06.cpp` |
| 07, 08, 24 | `frontier.py`, `check_d4_census_rules.py`, `check_d4_enumeration.py` | `step_census.cpp`, `census.cpp`, `rules.cpp` |
| 09 to 16 | `check_d4_tables.py`, `check_d4_catalog.py`, `D4/freepart.py --seed 9`, `D4/w286_cover.py`, `D4/seed11.py`, `D4/shape_caps.py`, `D4/k2_analytic.py`, `check_d4_matching.py` | `steps_quick.cpp`, `tables.cpp`, `catalog.cpp`, `fpart.cpp` |
| 17, 19, 20 | `check_d4_two_anchor.py`, `check_d4_higher_anchors.py 3`, `check_d4_higher_anchors.py 4` | `bank.cpp` |
| 18 | `check_d4_t12.py` | `step18.cpp`, `t12.cpp` |
| 21 | `check_d4_seeds.py` | `sat.cpp` |
| 22 | `check_d4_w287.py` | `step22.cpp`, `typesys.cpp` |
| 23 | `checkpoint8/endpoints.py 4` | `steps_quick.cpp` |
| 25 | `check_d4_census_rule_proofs.py` | `step25.cpp` (the 17 rules, the formulas, the driver), `s25_core.cpp` (covers, hashes, certificate checks), `cnf25.cpp` (two graph CNF builders), `cnfb.hpp` (the `t9_W289_cnf` classes, shared with step 22), `pins25.inc` |

Step 26 (slack floors) is in `../slack`, steps 1 to 5 are in `../d4base`, and the driver is in `../driver`. The Python files lived under `verify/graph/work/active/g-a74ebb3957e4/` and `verify/graph/work/completed/2026-11-25-checkpoint8-verification/`. The package README gives the full path of the data of each step.

## Build

`sh build.sh` builds `bin/d4graph`. `sh build.sh lib` builds `bin/libd4graph.a`, which holds every object except `main` and none of `common/`. `../d4base` links this library for steps 4 and 5 through `src/frontier_api.hpp` (`d4g::frontier_audit()`, the C++ counterpart of `frontier.audit()`). `sh ../build.sh` builds everything in order.

The flags are `-std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra -Wpedantic -Wshadow`, with `-Werror` for clang. You need FLINT 3, GMP, MPFR and liblzma (Homebrew `xz`, Debian `liblzma-dev`, for the `.xz` data files of step 22). `../buildenv.sh` finds them: `CXX` chooses the compiler, `FLINT_PREFIX` the FLINT folder (else `pkg-config`, then `/opt/homebrew`, `/usr/local` and `/usr`), and `pkg-config` or `CPPFLAGS` and `LDFLAGS_EXTRA` the liblzma flags.

Steps 21, 22 and 25 need `cadical` on `PATH` and `drat-trim` through `DRAT_TRIM` or `PATH`. Steps 24 and 25 compile shipped C++ files at run time with `CXX` or the first of `g++`, `c++` and `clang++` on `PATH`.

Each SAT row reports the solver status and normal exit code. Step 21 has 11 UNSAT claims and four positive controls. For a positive control, CaDiCaL must exit 10 with `s SATISFIABLE`. The checker records the assignment, requires exactly one literal for every declared variable, and evaluates every clause of the generated CNF. Positive controls do not prove exclusions.

For an exclusion, CaDiCaL must exit 20 with `s UNSATISFIABLE`. Step 21 UNSAT runs `cadical -q --binary FORMULA FIFO`. A relay validates the entire binary stream through EOF and forwards it to `drat-trim FORMULA -i -t 20000` on stdin. Every record must start with `a` or `d`, contain canonical base-128 literal codes in the checker's signed-integer range (2 through `INT_MAX`), and end in zero. At least one **addition** must be empty. Records after the empty addition are still checked. The relay must exit zero and the checker must exit zero with exactly one `s VERIFIED` status. A broken child, pipe, or wait fails the step. The supervisor closes the FIFO's temporary writer when the solver exits and kills and reaps outstanding children on error, including failure before the solver opens the FIFO.

The proof occupies no regular file, compressed or otherwise. The relay uses a 64 KiB buffer plus kernel pipes. Each of the solver's and checker's stdout and stderr files is limited to 1 MiB (at most 4 MiB total per active seed, plus its small CNF and scratch metadata). There is no total proof-byte or internal RSS cap. The checker retains a clause database in memory; streaming bounds **disk**, not checker RAM. Keep the release storage and memory guards enabled. The 20,000-second option is the checker's timeout, not an end-to-end deadline. For measured resource context see [the targeted replay](tests/SAT_REPLAY.md#binary-seed-stream).

Steps 22 and 25 still use text proofs. Normally a fresh proof must contain an empty-clause derivation and `drat-trim` must exit zero with exactly one `s VERIFIED` status. If the input itself contains an empty clause, the checker can instead parse the entire CNF, check its counts, literal ranges and terminators, and report that clause's one-based index. The empty disjunction is false for every assignment. No DRAT result is claimed on that path. No diagnostic text or nonzero checker exit establishes UNSAT.

`main.cpp` and the driver refuse an `NDEBUG` build, as the Python refused `-O`. No proof check in this folder is an `assert`.

## Arguments

Most steps take none. The driver passes these:

- `step11 --seed 9`
- `step21 [CLAIM ...]`, where a claim is `n,a,q` or `n,a,q,sat`. With no claim it checks the 15 claims in `src/seed_claims.hpp`, which the driver includes to check its four groups of step 21.
- `step22 --work DIR`, the parent of the scratch folder.
- `step23 4`
- `step25 [--second-checker] [RULE ...]`. The rule names are those of the 17 rule results that step 25 prints.

## Where the C++ reimplements Python text that is gone

- The census (steps 7, 8 and 24, and the replay inside steps 4 and 5). The Python ran the text of `graph22_v32_census.py`, which held 49 `if/elif ... kind = '...'` rules. Step 8 edited that text with a regular expression. The C++ has the 49 predicates written out (`src/rules.cpp`, with the kinds in `src/census.cpp`). While the file was shipped, the C++ also checked the order of the rules in the text, the counting hook and the file's digest. Now it compares the digest that the receipt `d4/fresh/result.json` records in `sha256.producer` with the constant `PRODUCER_SHA256`. The checks of the text are gone with the file.
- The catalogue verifier (`alpha4_triangle_free_catalog_verify.py`). Its receipt carries the digest of the file in `source_sha256`. The C++ writes the constant `CATALOG_VERIFIER_SHA256` there, so that the output of step 11 still equals the shipped receipt.
- The CNF writers. The `seqcounter` cardinality encoding of step 21 and the graph CNF builders of step 22 write the same bytes as the Python did (python-sat for step 21, `t9_W289_cnf.py` for step 22).
- Step 25, the 17 `prove()` functions. The Python edited two producer files in a temporary copy and imported 82 producer files. The C++ reimplements their mathematics: the covers, the type systems, the integer Farkas certificates, the graph CNFs, and the arithmetic and exhaustive small-graph checks. `src/pins25.inc` lists the former path and SHA-256 digest of each of the 82 files, as a record. Nothing reads it. While the files were shipped, the C++ refused to run when one differed, because it would then no longer be a port of that text. The receipt of the six W288 graphs lists five of the Python files with their digests in `input_sha256`. Step 25 compares each recorded digest with the table `FORMER_W288_INPUTS` in `src/step25.cpp` and refuses a name that is not in it. It does not write the temporary receipts, because a trace of the Python showed that only the `status` of each result was read.

## Differences from the Python

None of these changes a verdict on the shipped data.

- The C++ is stricter about JSON numbers. It rejects a float equal to an integer (for example `623.0`) where the Python needs an integer or an index, and a `bool` in a dual certificate, which the Python accepts through `isinstance(x, int)`. It rejects a negative case index, which the Python would count from the end. Where the Python only compares with `==`, both accept equal values.
- While the pinned files were shipped, a change to one that the Python accepted, such as a comment, was rejected by the C++.
- Step 22 writes no temporary receipts. It does not rebuild the provenance fields (paths and digests of the producer's own sources) of the producer results.
- `seqcounter` refuses a bound within one of the literal count. The Python special-cases that case, and no checker reaches it.
- The large dual files of step 22 are read with the `certificates` array streamed one element at a time. Like `json.loads`, the reader keeps the last of two equal `certificates` keys. It refuses a top-level key that spells `certificates` with an escape (`s`), which `json.loads` would accept.
- Where a bank checked that `coverage.py` was the file next to the script, the C++ has nothing to compare, because it is the code.
- `json.dumps` sorted integer keys numerically before it converted them to text. The C++ objects sort the text. The one place that could differ (`lifts_by_representative` of the matching inventory) is guarded and rejects a key set whose two orders differ.
- Error messages show the exception name `Exception` where the Python showed its class.

## Tests

The tests are in `tests/`.

- `sh tests/run_sat_controls.sh` builds and runs the SAT and process controls, including real solver/checker verdicts, forged statuses, a signal, a failed wait, damaged proofs and formulas, and malformed or false SAT assignments. It does not invoke the package driver.
- `sh tests/run_seed_stream.sh` (after `sh build.sh`) runs a real binary seed replay, a genuine proof with a truncated trailing deletion, bad literal and record encodings, a false proof against the real checker, and early process failures. It does not run the full driver.

- `run_rules.sh` runs `d4graph rules_check` on the 5,403 queries in `tests/golden/rules_cases.txt` and compares the output with `tests/golden/rules_ref.txt`. A query is `e t d1..d22`, and a result line holds the values of the anchor, induced, class and amplified bounds and the 47 rule predicates. The reference lines are frozen results of the Python census producer. The files are every third query of the 16,207 that the port tests used.
- `run_api_test.sh` tests the library and `frontier_api.hpp`. The output of `frontier_api_test` must equal the shipped `frontier.json`.
- `digest_controls.sh WORKDIR` holds the negative controls for the constants that replaced the Python files. In a scratch copy of the evidence folder it damages the digest that the census receipt records (steps 7 and 24 must reject it), checks that step 11 equals its receipt and differs from a receipt with a changed `source_sha256`, and sends right and wrong digests to the step 25 table through `d4graph s25_dump former_digest NAME SHA` (the right one is accepted, a changed one, the digest of another file and an unknown name are refused).

The test hooks of `d4graph` (`rules_check`, `census_kinds`, `census_single`, `census_dump`, `bank_validate`, `streamed_check`, `seed_cnf`, `seqcounter`, `w287_cnf`, `s25_dump`) are not used by the driver. Python scripts drove most of them: they compared the C++ with the Python on generated cases and on mutated copies of the package. Those scripts, and the shell scripts that compared logs with a Python run, were removed with the Python.
