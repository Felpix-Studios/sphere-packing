# D4 slack floors in C++ (step 26)

This folder is the C++ implementation of step 26, the slack floors of prefix entry 22. It was ported from `check_d4_slack.py` and from the part of the Python source tree under `verify/graph/work/completed/2026-11-24-optimization-audit/d4resume/proof/` that its three stages and the shared-00 replay executed. Earlier versions of the package shipped those Python files. They were removed on 29 November 2026. There is one C++ unit per Python module, and the first comment of each source file names the module it was ported from. The main [README](../../../README.md) explains how the C++ and the removed Python relate.

## Build

    sh verify/cpp/slack/build.sh

You need a C++17 compiler and FLINT 3 with GMP and MPFR. `build.sh` compiles the units it needs from `verify/cpp/common/` and `verify/cpp/d4base/src/` itself, so no other part has to be built first. `../buildenv.sh` sets the compiler and the FLINT flags: `CXX` chooses the compiler, and `FLINT_PREFIX` the FLINT folder, which is otherwise found through `pkg-config` and then under `/opt/homebrew`, `/usr/local` and `/usr`. The flags are `-std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra -Wpedantic -Wshadow`, with `-Werror` for clang. The program refuses an `NDEBUG` build.

## Program

    verify/cpp/slack/bin/check_d4_slack [--base OUT/base]

`check_d4_slack` starts the three stages and the shared-00 replay as child processes of itself (`--stage NAME --out DIR`). They run four at a time, as in the Python checker. The environment variable `D4_SLACK_JOBS` (1 to 4, default 4) bounds how many run at the same time. With `--base OUT/base` the program also compares the 128 stored base receipts with the fresh step 1 receipts, as the Python checker did. It prints the lines and the JSON of the Python checker, except one progress line (see below), and ends with `"status": "D4_SLACK_FLOORS_PASS"`.

Each stage writes the same `result.json` as the Python stage did. On the shipped data these files are byte-identical with the shipped replays. A stage also writes `launch.json`, `rounding.json` and `terminal.json`. The command in `launch.json` is the C++ command line of the stage. The graph-anchor stage replays the chain of sealed receipts from `price_joint` down to `rank_joint`. Each level replays the level below and compares its result with the sealed receipt.

## Differences from the Python

All of these were checked against the Python on the shipped data and on mutated inputs while the Python was in the package. None changes a verdict.

- The Python rewrote the source of four functions with `exec`. The C++ passes the changes as parameters. The Python checked that each rewritten function came from a named file, and the C++ has nothing to compare there. The sealed `MANIFEST.json` records the size and digest of seven Python verifier files of the November 24 package copy. The C++ compares each recorded entry with the values that the files had, as constants in `src/fixed.cpp` (`matches_former_input`), and no longer hashes the files. It also no longer compares the hardened `bern.py` in the source tree with the one in `verify/truncated_cell/`, because both are gone. So the line `PASS 45 certificate copies and the interval primitives equal the package files` became `PASS 45 certificate copies equal the package files`.
- The Python patched `correlate.save` at run time. The C++ stages take an explicit output folder with the same rule that a result file is created exclusively.
- `pynauty.canon_label` (used by `monitor/core_orbits.py` to deduplicate graphs of at most nine vertices) was replaced by an own canonical form (`src/core_orbits.cpp`). Both give the same isomorphism classes. The representatives differ. Every count and signature set that the stage reads is the same for any representative.
- The progress lines that the Python printed inside a stage are not reproduced.
- `fund_joint.prove_mixed` throws when the target is not proved. The Python returned an UNRESOLVED record, and every caller then rejected because the saved row is PASS. `shared00.run` is ported in replay mode only, which is the only mode the stage uses. Parts of `price_small` and the selection modes of the chain that no stage runs are not ported.
- `launch.json` and `terminal.json` carry different times and process numbers. Nothing reads them.

## Tests

The Python oracles that the tests used are gone. Their output was frozen once, with the Python producer code, into the golden files under `tests/golden/`. Each file is under 1 MB. The C++ unit tests must reproduce them.

| C++ test | Golden file | What it compares |
|---|---|---|
| `tests/core_test.cpp` | `joint.txt` | `passage.Joint` and its evaluations |
| `tests/sign_test.cpp` | `sign.txt` | the triangle table, tallies and cover certificate |
| `tests/stage_unit_test.cpp` | `stage_units.txt` | corner tensors, local thresholds, the sealed T checker, `prove_pair_band` |
| `tests/price_base_test.cpp` | `price_base.txt` | `low_paths`, `edge_bound`, `degree_profile`, `degree_witness`, `leaf_choices`, `cubic_masks` |
| `tests/chain_unit_test.cpp` | `chain_units.txt` | the signature spectra, core budgets, incidence, cohort, pointwise and mixed budgets, `next_count_price`, and one digest per census class of the chain. The file keeps the 1,321 of 1,479 lines that have at most 2,000 characters. |
| `tests/core_orbits_test.cpp` | `core_orbits.txt` | the own canonical form against pynauty (classes of all cores up to eight vertices, 7,665 tagged graphs). The dump is the output of pynauty. |

`sh verify/cpp/slack/tests/run_twins.sh` builds these programs, runs them and compares. It exits 0 only if all six agree.

These tests replay sealed receipts and need no golden file. A mismatch throws.

| C++ test | What it replays |
|---|---|
| `tests/rank_joint_test.cpp`, `profiles_test.cpp`, `cubic_test.cpp`, `chain_test.cpp LEVEL` | one level of the chain (`colors`, `nine`, `ties`, `tags`, `four`, `rank`, `bulk`, `incidence`, `cohort`, `pointwise`, `mixed`, `joint`) against the sealed receipt |

Build them with

    sh verify/cpp/slack/build.sh rank_joint_test profiles_test cubic_test chain_test

Scripts that run the program from a fresh copy:

| Script | What it does |
|---|---|
| `tests/run_stages.sh WORKDIR` | the four stages from a fresh copy with a stripped environment, byte comparison with the shipped replays |
| `tests/run_slack.sh WORKDIR BASE_OUT [REF_LOG]` | the whole program from a fresh copy with a stripped environment, standard output against a reference log if one is given, and the digests of the copy before and after |
| `tests/digest_controls.sh WORKDIR` | negative controls for the constants that replaced the Python files: nine damaged entries of the sealed manifest (the digest of each of the seven files, and the size and the path of one) must each be rejected |

`SAFE_PATH` replaces the `PATH` of the stripped environment of the first two scripts.

The tests that ran the Python and the C++ on the same mutated inputs (the mutation tests of the stage processes, of the chain replay and of the main process) were removed with the Python. `finish_test`, a test-only program that read recorded stage results from a folder, was removed with them.
