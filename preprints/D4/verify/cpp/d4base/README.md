# D4 base steps in C++ (steps 1 to 5)

This folder is the C++ implementation of steps 1 to 5. It covers the 43 base certificates and their assembly, with the three control suites, the sixth radial kernel, the link of the base receipts to the branch table, and the two final assemblies. It was ported from Python checkers (`verify/verify_all.py`, `verify/order_stat/`, `verify/truncated_cell/`, `verify/assemble.py`, `verify/link_base.py`, `check_d4_target.py` and `current_d4.py`) that earlier versions of the package shipped and that were removed on 29 November 2026. The main [README](../../../README.md) explains how the C++ and the removed Python relate.

## Build

You need a C++17 compiler and FLINT 3 with GMP and MPFR. The simplest build is `sh verify/cpp/build.sh`, which builds every part in the right order. To build only this folder, build the census library of `../graph` first, because steps 4 and 5 replay the census with it:

    sh verify/cpp/graph/build.sh lib
    sh verify/cpp/d4base/build.sh [target ...]

Without a target, `build.sh` builds every program in the table below, plus `diff_tests`. It exits with status 3 when `verify/cpp/graph/bin/libd4graph.a` is missing. Set `GRAPH_LIB` to use a library at another path. `../buildenv.sh` sets the compiler and the FLINT flags: `CXX` chooses the compiler, and `FLINT_PREFIX` the FLINT folder, which is otherwise found through `pkg-config` and then under `/opt/homebrew`, `/usr/local` and `/usr`. The flags are `-std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra -Wpedantic -Wshadow`, with `-Werror` for clang. The shared code is in `verify/cpp/common/`.

Two more targets, `check_d4_target_shipped` and `current_d4_shipped`, are for tests only. They read the shipped `frontier.json` instead of replaying the census, and they print a warning on stderr. The driver does not use them.

## Programs

Each program is in `verify/cpp/d4base/bin/`.

| Program | Ported from (a Python file that earlier versions shipped) |
|---|---|
| `verify_all --out OUT --workers W` | `verify/verify_all.py --out OUT --workers W` |
| `verify_order_stat CERT [RECEIPT]` | `verify/order_stat/verify_order_stat.py CERT [RECEIPT]` |
| `verify_typed CERT VECTORS OUT` | `verify/truncated_cell/verify_typed.py CERT VECTORS OUT` |
| `assemble OUT [--data DATA] [--write-recorded]` | `verify/assemble.py OUT [--data DATA] [--write-recorded]` |
| `test_verifier`, `test_controls`, `test_assemble OUT` | the three control suites |
| `link_base BASE_OUT RADIAL_RECEIPT` | `verify/link_base.py BASE_OUT RADIAL_RECEIPT` |
| `check_d4_target [--incumbent]` | `check_d4_target.py [--incumbent]` |
| `current_d4` | `current_d4.py` |

`verify_all` starts `verify_typed`, `assemble`, `test_verifier`, `test_controls` and `test_assemble` from the same `bin/` folder, so build all of them.

Each program finds the package from its own location (`verify/cpp/d4base/bin/NAME`). `D4_PKG_ROOT` overrides that. Output text, receipts and verdicts matched those of the Python files, apart from timing fields, while the Python was in the package. An error message can show a different exception name. Steps 4 and 5 call the census replay of `../graph`. At start, every program checks the floating-point environment (`require_ieee_environment` in `src/pynum.cpp`): the control register (MXCSR on x86-64, FPCR on AArch64) and the arithmetic itself. On another architecture it stops.

## Tests

    sh verify/cpp/d4base/tests/run_tests.sh SCRATCH_DIR

This builds the test programs and runs two groups of tests.

- The differential test. `diff_tests` calls the C++ functions on the cases in `tests/cases.txt` and compares exact rationals as text, binary64 numbers by bit pattern, and Arb balls by exact midpoint and radius. The cases are frozen results of the Python functions that earlier versions of the package shipped. The file is a stratified sample of 658 of the 34,690 distinct cases that the port tests used (31 kinds of function, random and edge inputs).
- The control suites. `test_verifier` and `test_controls` run the corrupted-input suites of the order-statistic and typed checkers. `test_controls` also changes the floating-point rounding mode and the flush-to-zero flags and requires `require_ieee_environment` to reject each one. On AArch64 it skips the bit FIZ, which the CPU may not implement, and counts only the bits that take effect.

`test_assemble OUT_DIR` runs the 32 assembly controls on the output folder of step 1. Step 1 runs it too.

`tests/run_steps1to5.sh WORKDIR [--workers W] [--graph-lib LIB]` runs steps 1 to 5 from a fresh copy of the package, with a stripped environment, and checks the pass condition of each step. It then checks that the SHA-256 digests of the copy are the same before and after the run. `WORKDIR` must not exist. `SAFE_PATH` replaces the `PATH` of the stripped environment.

The input regression test (malformed inputs through both implementations), the mutation test of the receipts and census inputs of steps 4 and 5 (the same verdict in the Python and the C++), and the receipt comparison tool needed the Python files. They were removed with them.
