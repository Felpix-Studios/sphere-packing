# D4 driver in C++

`bin/d4_run_all` runs the C++ checkers of all 27 steps and ends with a verdict. It was ported from `verify/run_all.py`, a Python driver that earlier versions of the package shipped and that was removed on 29 November 2026. The main [README](../../../README.md) explains how the C++ and the removed Python relate.

## Build

`sh verify/cpp/build.sh` builds every part, including this program. To build only the driver, run `sh verify/cpp/driver/build.sh`. The driver itself needs only the shared code in `verify/cpp/common/` and the header `verify/cpp/graph/src/seed_claims.hpp`, but a row fails when its program is missing, so build the other parts too. The driver refuses an `NDEBUG` build at compile time.

## Run

    verify/cpp/driver/bin/d4_run_all --out NEW_EMPTY_FOLDER [--jobs N] [--workers W] [--quick] [--second-checker]

| Option | Meaning |
|---|---|
| `--out OUT` | Required. A folder that does not exist yet and lies outside the package. |
| `--jobs N` | Cores used at a time. Default 4. |
| `--workers W` | Worker processes of step 1. Default 2, and never more than `--jobs`. |
| `--quick` | Skip the nine long steps (1, 2, 3, 19, 20, 21, 22, 25 and 26); step 27 is skipped because its base link is missing. Print what was not checked, and end with `D4_PACKAGE_QUICK_CHECK_PASS`. |
| `--second-checker` | Pass `--second-checker` to step 25. |

`--option=value` works as well as `--option value`. The exit status is 0 on a pass, 1 on a failed row or an invalid `OUT`, `--jobs` or `--workers`, and 2 on an unknown or malformed option.

The driver runs the 27 steps as 30 rows. Step 21 is four processes over disjoint groups of its 15 claims, and the driver checks that the groups are exactly the list of 15 claims in `../graph/src/seed_claims.hpp`, which step 21 runs by default. The driver includes that header when it is built. At most `--jobs` cores run at a time. The row names, the order of starts, the per-row logs in `OUT/logs`, `OUT/summary.json` and the final lines are those of the Python driver. The logs start with the C++ command line.

A row passes only if its program exits 0 and its output has the expected token or equals the shipped receipt. A missing program, a program that fails, and output that is not valid UTF-8 all make the row fail. A row that needs a failed row does not run and counts as failed. A run ends with `D4_PACKAGE_CHECK_PASS` and exit 0, or with `D4_PACKAGE_CHECK_FAIL` and exit 1.

## Programs

| Steps | Program |
|---|---|
| 1 to 5 | `d4base/bin/verify_all`, `verify_order_stat`, `link_base`, `check_d4_target`, `current_d4` |
| 6 to 25 | `graph/bin/d4graph stepNN` |
| 26 | `slack/bin/check_d4_slack --base OUT/base` |
| 27 | `driver/bin/check_flag_exterior`, exact expected output in `data/flag-endpoint.json` |

Steps 21, 22 and 25 need `cadical` on `PATH` and `drat-trim` through `DRAT_TRIM` or `PATH`. Steps 24 and 25 compile shipped C++ files at run time with `CXX` or the first of `g++`, `c++` and `clang++` on `PATH`. The driver sets the thread-count variables of OpenMP, OpenBLAS, MKL and the macOS Accelerate library to 1 for every row.

## Tests

`tests/fresh_run.sh WORKDIR [--jobs N] [--workers W] [--quick] [--second-checker]` copies the package without build products to a folder outside the project and builds it there. It runs the driver with a stripped environment (`env -i`, with `DRAT_TRIM` passed through) and requires exit 0 and equal SHA-256 lists of the copy before and after. Set `DRAT_TRIM` before you call it. `WORKDIR` must not exist. `SAFE_PATH` replaces the `PATH` of the stripped environment, and `CXX`, `FLINT_PREFIX`, `CPPFLAGS` and `LDFLAGS_EXTRA` reach the build.

The driver tests that damaged copies of the package and compared the exit codes and the per-row results of this driver and of the Python driver needed the Python driver. They were removed with it.
