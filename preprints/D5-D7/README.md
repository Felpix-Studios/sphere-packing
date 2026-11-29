# Sphere packing upper bounds in dimensions five, six and seven

The bounds below cover all packings. On 29 November 2026 a fresh clone passed all three full drivers with the revised converter and D7 endpoint. The terminal release receipt was `D567_PASS` (child and supervisor exit 0).

- Every packing of congruent balls in R^5 has upper density below **0.504437299023207**.
- Every packing of congruent balls in R^6 has upper density below **0.400340550250618**.
- Every packing of congruent balls in R^7 has upper density below **7968534799/25000000000 = 0.318741391960**.

For comparison, the densest known packings have density pi^2 sqrt2/30 = 0.465258 (D5), pi^3/(48 sqrt3) = 0.372948 (E6) and pi^3/105 = 0.295298 (E7). These are upper bounds only. They do not prove that D5, E6 or E7 is optimal.

The proofs are computer-assisted. They are not formalized in Lean. No independent human has reviewed them.

The checkers are C++ programs under `verify/cpp/`. They were ported from Python checkers that earlier versions of this package shipped. AI models audited those Python checkers, and the author reran their checks. The C++ was tested against them with differential unit tests, an end-to-end comparison of every output record, and every negative control and mutation test, and it replaced them. This version ships no Python. For R^7 a second checker, written by an AI model with no shared code, also passed. See [Port from Python](#port-from-python).

## Method

One method gives all three bounds; [paper.pdf](paper.pdf) writes it once for general dimension n. Use unit balls, so centres are at least 2 apart. Cut each Voronoi cell with the ball of radius R about its centre (R^2 = 169/100 for n = 5, 167/100 for n = 6, 8/5 for n = 7). The truncated cell has volume V_n(R) - U, where U is the volume of the union of the caps cut off by neighbours closer than 2R.

- The third-order Bonferroni inequality bounds U above by caps minus pair overlaps plus triple overlaps, for any number of neighbours.
- Caps and pair overlaps have closed forms. A triple overlap vanishes once one neighbour is at distance at least sqrt(12 - 4/(R^2 - 1)). Otherwise an integral over a simplex bounds it.
- One exact rational certificate per dimension adds a positive definite two-point kernel and nested three-point blocks of Bachoc-Vallentin type (three shells for n = 5, 6; two for n = 7). If three sign conditions hold, on points (D), pairs (P) and triples (T), then U is at most a constant read from the certificate.
- A computer checks the conditions with exact rationals, Arb ball arithmetic and outward-rounded binary64 Bernstein bounds. For n = 5 and 6, a separate C++ core first proves that every tail triple polynomial is nonpositive on its whole domain (the polynomial lemma), and (T) relies on this. The n = 7 checker has no such lemma and no polynomial core: its (T) traversal proves the polynomial sign on the zero-overlap region itself.

No neighbour-count bounds or outside certificates are used.

| | n = 5 | n = 6 | n = 7 |
|---|---|---|---|
| R^2 | 169/100 | 167/100 | 8/5 |
| shells | 107/50, 9/4, 5/2 | 107/50, 111/50, 123/50 | 107/50, 231/100 |
| Gegenbauer degree; three-point degrees | 16; 14, 6, 6 | 14; 12, 8, 6 | 14; 10, 6 |
| exact PSD blocks | 46 | 44 | 33 |
| D / P / T boxes | 16 / 174,998 / 12,042 | 74 / 1,493,156 / 7,423 | 13 / 393,294 / 5,972,646 |
| polynomial lemma boxes | 102,983 | 1,948,951 | not used |
| density bound | 0.50443729902320616526... | 0.40034055025061786827... | 0.31874139195843576757... |

The n = 7 margin is thin: the claim exceeds the density enclosure by 1.56e-12.

## Layout

- `paper.pdf`: the paper.
- `data/D5/D5_BONF_R8_5_2BLK.json`, `data/D6/D6_BONF_R8_5_2BLK.json`: the exact rational certificates. The names are historical: `R8_5` recalls the radius R^2 = 8/5 of an earlier search, but the certificates use R^2 = 169/100 (D5) and 167/100 (D6), as their `R_sq` fields say. The names are kept because the drivers, `check_endpoint` and the replay records refer to these file names.
- `data/D5/partition.json`: the exact dyadic split of the D5 (T) domain into 858 leaves. It holds geometry only, no signs. The replay reads only each leaf's index, shell, split path, root and box. Its header fields (the certificate and verifier hashes, the `/workspace/...` paths, the generator) are historical and no program reads them; the certificate hash there is not that of the shipped certificate. The cover is proved by two exact checks, not by regenerating the file: the replay checks that the split paths form a complete binary tree whose leaves are the stated boxes, and `check_endpoint` checks, with code of its own, that the boxes lie in each root cube, have disjoint interiors and fill its volume exactly. The program that made the split is not shipped and is not needed. Any exact cover would prove (T); the expected counts (858 leaves, 12,042 (T) boxes) are those of this split.
- `data/D5/endpoint-2026-11-25.json`, `data/D6/endpoint-2026-11-25.json`: the endpoint summaries of the original 2026-11-25 verification. `check_endpoint` requires its recomputed values to equal them.
- `data/D7/D7_BONF_z160c_r2.json`: the exact rational D7 certificate (SHA-256 `21242eac...df204`). `data/D7/receipt-2026-11-27.json`: the receipt of the author's final run on 2026-11-27, with local path prefixes replaced by `<repo>/`. That run used the Python checker, so the receipt names the SHA-256 of that checker, which this version of the package no longer ships (see [Quick and fast tiers of D7](#quick-and-fast-tiers-of-d7)). The quick run reads the receipt. `data/D7/heavy-components-2026-11-27/`: six component records of that run, used by the fast tier.
- `verify/D5/polynomial_core.cpp`, `verify/D6/polynomial_core.cpp`: the pinned C++ core of the polynomial lemma. The two files are identical. The checkers compile the core at run time and refuse to run if its SHA-256 differs from the pinned value.
- `verify/cpp/`: everything else that runs.
  - `build.sh`, `build_d6.sh`, `build_d7.sh`, `buildenv.sh`: the build scripts. They write into `verify/cpp/bin/`, which the package does not ship.
  - `run_d5_d6.sh`: the driver for D5 or D6. `D7/run_d7.cpp` is the driver for D7.
  - `common/`: the shared layer (exact fractions, JSON, binary64 formatting and arithmetic, Arb helpers, the polynomial lemma, the triple-overlap bounds).
  - `D5/`, `D6/`, `D7/`: the certificate checkers (`d5.cpp`, `d6.cpp`, `d7.cpp`), the global-passage checkers and the certificate controls.
  - `replay/`: the replay drivers and the stages they call, and the endpoint consumer `check_endpoint`.
  - `controls/`: the negative controls that run outside the replay.
  - `data/d7_geometry_samples.json`: the fixed sample points of the D7 geometry test.
  - `tests/`: the unit tests with their recorded cases, a test script, and a script that runs the drivers from a fresh copy.

The first line of most C++ sources names the Python file that the source was ported from. Those files are not part of this package. See [Port from Python](#port-from-python).

## Requirements

- A C++17 compiler: GCC 11 or newer, or clang with a standard library that has floating-point `std::to_chars` (libstdc++ 11 or newer, or the library of Apple clang 21). The scripts call `c++`; set `CXX` to use another compiler (one program name or path).
- FLINT 3 with GMP and MPFR. The build used FLINT 3.6.0, GMP 6.3.0 and MPFR 4.2.2. The scripts look for FLINT in this order: `FLINT_PREFIX` (the folder with `include/flint/arb.h`), then `pkg-config flint`, then `/opt/homebrew`, `/usr/local` and `/usr`. Set `CPPFLAGS` and `LDFLAGS_EXTRA` if GMP or MPFR sit somewhere else.
- POSIX `sh`, `find`, `sort`, `tr`, `cut`, and one of `sha256sum`, `shasum` or `openssl` for the build scripts.
- For D5 and D6 only: a writable folder that allows executable files, `$TMPDIR` or else `/tmp`. The polynomial lemma compiles the pinned core there with `-O3 -std=c++17 -ffp-contract=off -fno-fast-math -shared -fPIC` and loads it. It uses the compiler named by `CXX` if that is set when the checker runs, else the compiler that built the checkers. On Linux with glibc before 2.34 the build adds `-ldl`. D7 compiles nothing at run time.
- IEEE binary64 with round-to-nearest and gradual underflow, computed in SSE2 or AArch64 registers. The code refuses to compile for x87 arithmetic or with `-ffast-math`, and the programs test the rounding mode and gradual underflow at run time.

### Platforms

Tested: macOS 27 on arm64 with Apple clang 21.0.0.

Linux is untested. No Linux machine or container was available when the Python was removed. The code was made portable by construction, for GCC or clang on x86-64 or aarch64 with glibc:

- The path of the running program comes from `readlink("/proc/self/exe")` on Linux and `_NSGetExecutablePath` on macOS. Any other system fails to compile.
- The environment controls (`test_environment`) set the rounding mode through `fesetround`, and flush-to-zero through the AArch64 `FPCR` or the x86-64 `MXCSR` (flush-to-zero and denormals-are-zero). On another CPU the program exits 1, so the driver fails instead of passing without a test.
- The build scripts are POSIX `sh` and were run under `dash`. `-Werror` is used with clang only; GCC shows warnings but does not stop on them. The scripts always pass `-ffp-contract=off`, which GCC needs to forbid fused multiply-add. Do not add `-march=native` or `-ffast-math`.
- The standard headers each file needs are included by name. GCC 15.2 (Homebrew, on macOS) compiled every source without a warning against libstdc++, and the unit tests, the controls and the D7 fast tier passed with that build and gave the same records as the clang build. The part GCC could not build on macOS is `common/util.cpp`, because an Apple header it includes is not valid for GCC; there a stand-in header was used. The two untested lines are therefore the Linux branch of `common/util.cpp` and everything that depends on glibc.
- The unit tests and controls also passed with clang and `-funsigned-char`, which is the default `char` of aarch64 Linux.
- The x86-64 branch of `test_environment` compiled (it emits `stmxcsr` and `ldmxcsr`) but did not run.

No proof-relevant value depends on a libm function that can differ between systems. `sqrt` and the exact functions (`nextafter`, `ldexp`, `frexp`, `fmod`, `floor`, `trunc`, `nearbyint`, `fabs`, `copysign`) give the same result everywhere. All sine, cosine, logarithm, arctangent and similar values come from Arb balls in FLINT. `pow` from libm is called by `py::pow(double, double)`, which only the D5 certificate controls, an informational line of the D7 geometry test and a branch of the D7 endpoint that no shipped file reaches use. The pinned polynomial core calls `cos`, `sin`, `tan`, `acos`, `atan2` and `pow` in one float pre-filter that decides whether to try a costlier check. It never accepts a box, and the polynomial lemma runs with that filter switched off (the C++ lemma requires zero active checks and zero Arb callbacks). The printed enclosures of the density come from FLINT; another FLINT version may print a different valid ball, and then the endpoint comparison with the stored values can fail. Only FLINT 3.6.0 was tested.

Please report a Linux result, good or bad.

## Build

Run from this folder. The scripts write into `verify/cpp/bin/`. The binaries find the package from their own location (`verify/cpp/bin`), so keep them there.

```sh
sh verify/cpp/build.sh
```

`build.sh` builds the D5, D6 and D7 programs and the shared programs. It sources `D6/build.inc.sh` and `D7/build.inc.sh`, which run `build_d6.sh` and `build_d7.sh`. These two also run alone: `build_d7.sh` builds the D7 programs, `build_d6.sh` the D6-only programs. The three scripts use separate object folders (`bin/obj`, `bin/obj_d6`, `bin/obj_d7`). `build.sh` prints `D6 linked: yes`, `D7 linked: yes`, then `BUILD OK`, the compiler version and the flags.

The flags are `-std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra`, plus `-Werror` with clang. The scripts also build four `_ndebug` twins: `check_d5_global_passage_ndebug`, `check_d6_global_passage_ndebug`, `test_guard_ndebug` and `verify_d7_ndebug`. They are built with `NDEBUG` to test that the checkers refuse such a build. Do not use them to check.

Each script embeds the SHA-256 of every C++ source in the binaries and the name of the compiler. The polynomial lemma refuses to run if `verify/cpp/common/polylemma.cpp` has changed since the build. Rebuild after any change to a C++ source.

## Rerun

Run every command from this folder, after the build. Each driver needs a new output directory and refuses an existing one.

| Dimension | Command | Passes if |
|---|---|---|
| 5 | `sh verify/cpp/run_d5_d6.sh 5 OUT5 2` | exit 0 and the last line of `OUT5/exit_codes.txt` is `overall exit=0` |
| 6 | `sh verify/cpp/run_d5_d6.sh 6 OUT6` | exit 0 and `overall exit=0` |
| 7 | `verify/cpp/bin/run_d7 OUT7 4` | exit 0 and `overall exit=0` |

`run_d5_d6.sh` runs seven steps: the full replay, `check_endpoint`, the endpoint controls (only if the replay and endpoint passed), the guard controls, the (T) domain controls for the chosen dimension, the environment controls and the NaN control. The four controls that read only the package start first and run beside the replay; the endpoint and the endpoint controls wait for the replay. Inside the D6 replay the (T) traversal and the PSD, (D), (P) run are two processes that run at the same time; the (T) result is validated when the second process reaches (T). The D5 replay workers take leaves from one shared queue, slowest leaves first; every one of the 858 leaves must still have a passing record. The optional third argument is the number of D5 replay workers (default 2); D6 ignores it. Each driver run tests the guard controls and the (T) domain controls for its own dimension only, so run both to cover both. Each step's log is `OUT/<step>.log`, the replay output is `OUT/replay`. The script exits 2 if it does not run from this folder, if the binaries are not built, or if `OUT` exists. The C++ D5 replay was tested with 1 and 2 workers only. The D6 run uses 3 to 4 cores.

`run_d7` has three tiers. `JOBS` defaults to 4. The full release ran with 4 workers; earlier runs also tested 2.

| Tier | Command | Passes if |
|---|---|---|
| full | `verify/cpp/bin/run_d7 OUT7 4` | `overall exit=0`, `VERIFIED` with 3,504 components and zero reused, and `ENDPOINT_PASS` with all 3,504 records reread |
| fast | `verify/cpp/bin/run_d7 --fast OUT7 4` | `overall exit=0`, the line `FAST TIER ONLY, NOT THE FULL CHECK` in `exit_codes.txt`, and endpoint status `ENDPOINT_FAST_TIER_PASS` (never `ENDPOINT_PASS`) |
| quick | `verify/cpp/bin/run_d7 --quick OUT7` | `overall exit=0` and `ENDPOINT_RECEIPT_ONLY_PASS`; no fresh sign traversal |

Only a full run proves (P) and (T) and is what "verified" means here. The fast tier reruns the verifier on every component except six (T) cubes: `T_0_11_11_11`, `T_0_2_10_11`, `T_0_2_9_11`, `T_0_3_11_11`, `T_1_10_11_11`, `T_1_11_11_11`. It reproves (D), (P) on all 48 components and (T) on 3,450 of 3,456 cubes. For the six cubes it reuses the records in `data/D7/heavy-components-2026-11-27/`, which come from the full run of 2026-11-27 and name the certificate and the checker that wrote them; the endpoint requires the reused files to equal the shipped bytes. It is not the full check. The quick tier skips the verifier and runs the endpoint step on the bundled receipt: it trusts the receipt for (D), (P) and (T) and rechecks only the receipt's binding to the certificate and checker hashes, positivity, t/2, the density and the global passage.

`run_d7` exits 2 with a usage line if it gets no `OUT_DIR`. It exits 2 with `run from the package folder preprints/D5-D7` unless `data/D7/D7_BONF_z160c_r2.json` and `verify/cpp/D7/d7.cpp` exist, and with `refusing` if `OUT7` exists. Its steps are `geometry`, `global_passage`, `verifier` (not in the quick tier), `endpoint`, `controls` and `digest_controls`.

### Individual steps

| Step | Command | Expected ending |
|---|---|---|
| D5 full replay | `verify/cpp/bin/replay_fresh_d5_partition run --out OUT5 --jobs 2` | exit 0, `"status": "COMPLETE_FRESH_PARTITIONED_ALL_PACKINGS_PROOF_PASS"`, 858 components |
| D6 full replay | `verify/cpp/bin/replay_fresh_d6_monolithic --out OUT6` | exit 0, `"status": "COMPLETE_FRESH_MONOLITHIC_ALL_PACKINGS_PROOF_PASS"`, `"T_boxes": 7423`, `"polynomial_boxes": 1948951` |
| endpoint | `verify/cpp/bin/check_endpoint 5 OUT5` and `... 6 OUT6` | D5: `"D_P_T_boxes": [16, 174998, 12042]`, 102983 polynomial-lemma boxes in every component, `ENDPOINT D5: PASS`. D6: `"D_P_T_boxes": [74, 1493156, 7423]`, `ENDPOINT D6: PASS` |
| endpoint controls | `verify/cpp/bin/endpoint_controls 5 OUT5` and `... 6 OUT6` | `ENDPOINT CONTROLS D5: PASS (6 rejections)`, same for D6 |
| (T) domain controls | `verify/cpp/bin/t_domain_controls OUT_JSON [--dims 5 6]` | `T DOMAIN CONTROLS: PASS (dimensions 5, 6)`; the driver passes `--dims N` |
| guard controls | `verify/cpp/bin/test_guard --out OUT_JSON [--dims 5 6]` | `GUARD CONTROLS: PASS`; the driver passes `--dims N` |
| environment controls | `verify/cpp/bin/test_environment` | `ENVIRONMENT CONTROLS: PASS` |
| NaN control | `verify/cpp/bin/test_nan_core` | `NAN CORE CONTROLS: PASS` |
| D7 geometry | `verify/cpp/bin/test_geometry_d7` | `ALL GEOMETRY CHECKS PASSED` |
| D7 global passage | `verify/cpp/bin/check_d7_global_passage 8/5` | a line ending in `PASS` |
| D7 verifier | `verify/cpp/bin/verify_d7 data/D7/D7_BONF_z160c_r2.json --jobs 4 --n-pu 8 --n-t 12 --out OUT7/verifier --receipt OUT7/receipt.json` | exit 0, receipt with `"status": "VERIFIED"`, `"components": 3504`, `"components_reused_from_checkpoint": 0`, D 13 boxes, P 393,294, T 5,972,646 (shell 0: 5,843,296; shell 1: 129,350). It writes about 14 MB of component records |
| D7 endpoint | `verify/cpp/bin/endpoint_d7 data/D7/D7_BONF_z160c_r2.json OUT7/receipt.json OUT7/d7-endpoint.json OUT7/verifier/components` | `"status": "ENDPOINT_PASS"`, `"component_records_reread": 3504` |
| D7 controls | `verify/cpp/bin/test_controls_d7 data/D7/D7_BONF_z160c_r2.json OUT7/controls.json` | `ALL CONTROLS BEHAVED` |
| D7 digest controls | `verify/cpp/bin/test_digest_controls_d7 run data/D7/D7_BONF_z160c_r2.json OUT7/receipt.json OUT7/verifier/components - OUT7/digest_controls.json` | `ALL DIGEST CONTROLS BEHAVED` |

A replay passes only if it exits 0 and prints the final JSON with the status shown. `check_endpoint` passes only if it exits 0 and prints `ENDPOINT D5: PASS` or `ENDPOINT D6: PASS`. The density enclosures it prints are `0.504437299023206165260831588480...` and `0.400340550250617868272371201454...`. The D7 endpoint prints `0.318741391958435767574227162003...` at 400 bits. `OUT5` and `OUT6` are new directories; `OUT_JSON` is a file to write. `endpoint_controls` alters one record of a finished replay output at a time and restores it, so run it only after `check_endpoint` has passed on that output. The two replays write about 8 MB (D5) and 0.2 MB (D6).

Options the programs accept:

- `replay_fresh_d5_partition run`: `--out DIR` (required), `--jobs N` (1 to 64, default 2), `--geometry FILE` (default `data/D5/partition.json`), `--pair-max-depth N` (default 72), `--check-setup` (print the setup and stop), `--resume` (continue in an existing output whose partition record matches). The `_worker` subcommand is internal.
- `replay_fresh_d6_monolithic`: `--out DIR` (required), `--pair-max-depth N` (default 72), `--check-setup`, `--wait-for-T SECONDS` (default 7200; how long the stage consumer waits for the (T) result).
- `verify_d7`: `--receipt`, `--out`, `--resume`, `--jobs` (default 1), `--n-pd` (default 1), `--n-pu` (default 4), `--n-t` (default 4), `--quiet`, `--accept-shipped-records`. The driver passes `--n-pu 8 --n-t 12`, and the endpoint requires the partition (1, 8, 12).
- `endpoint_d7`: `[--receipt-from-earlier-verifier] [--seeded-from-earlier-verifier] CERT RECEIPT OUT_JSON [COMPONENT_DIR [SEEDED_DIR]]`.
- `verify_d5 CERT [--receipt PATH] [--quiet]` and `verify_d6` (same options) run the checker alone, with (P) failure depth 60. See the next section.

### The D5 and D6 check is the replay

Run alone, `verify_d5` and `verify_d6` stop (P) at subdivision depth 60, and for these certificates both then raise `Condition (P) FAILED` on rectangle (0,0) near u = 0.5633. The replays (`replay_fresh_d5_partition`, `replay_fresh_d6_monolithic`, or `run_d5_d6.sh`) run the same checker with (P) failure depth 72. The depth is a parameter (`pair_max_depth`) of the checker. It is not a soundness parameter. At every depth a box is accepted only by the same outward tests; the limit only decides when a box that has not closed is reported as a failure. Deeper subdivision splits the same boxes further at exact rational midpoints, each split carries its own rounding radius, and the outward pad of the geometric tests, (depth + 2) * 2^-51, grows with depth. So a larger limit can only refine boxes, never weaken a test. The D7 checker passes with its own limits and is run directly.

## What each replay does

1. Proves the polynomial lemma in the C++ core for the exact blocks of the certificate.
2. Runs the whole (T) traversal. For D5 it first rechecks the exact cover of the 858 leaves and then proves (T) on every leaf. For D6 it is one run per shell.
3. Reruns, in a fresh process, exact PSD of every block, (D), (P) (failure depth 72), and the density comparison. It binds the (T) result to the exact (T) inputs of the certificate and checks that five altered inputs are refused.
4. Runs the global-passage checker on the new receipt and the certificate negative controls (`test_d5_bonferroni`, `test_d6_bonferroni`).
5. Runs the global-passage regressions and 17 domain controls (each D segment, P rectangle and T shell is made to fail alone and must be rejected by name).

`check_endpoint` then rereads everything from the output directory. It requires the box counts above, recomputes the exact digest and root arrays of the polynomial lemma, rechecks the D5 cover (by the replay's tree check and by its own exact volume and disjointness check), rechecks PSD of every block by the signs of the coefficients of det(xI + A), and evaluates the density in 400-bit Arb.

The D7 run has no polynomial lemma. Its (T) traversal accepts a box where the triple overlap vanishes only if the raw Bernstein bound of the triple polynomial is nonpositive there. Where the overlap may be positive, it bounds the overlap at a norm corner raised as far as the separation allows (paper, Lemma on the raised corner). Its steps are:

1. `test_geometry_d7`: S_7, V_7, the pair overlap on all branches and its gradient against rigorous Arb integrals and finite differences; the simplex triple bound above an integral of the true overlap; Gegenbauer and transverse polynomials; PSD of the two- and three-point kernels on fixed points of S^6. Ends `ALL GEOMETRY CHECKS PASSED`.
2. `check_d7_global_passage 8/5`: the constant 2186 of the passage to all packings, in exact arithmetic.
3. `verify_d7`: exact PSD of all 33 blocks, (D), (P) and (T) over 3,504 exact components, and the density comparison. Each component record carries the worker's certificate and checker hashes, and the verifier rejects records whose hashes or box differ from its own.
4. `endpoint_d7`: binds the receipt to the hashes of the certificate and checker, requires the partition (1, 8, 12) and the box counts above, rechecks PSD of every block by the signs of the coefficients of det(xI + A), checks t/2, evaluates the density at 400 bits and reruns step 2. In a full run it also rereads all 3,504 component records: each passed under the same hashes, the box counts sum to the receipt, and the boxes tile every (P) and (T) root domain on an exact rational grid containing the legal domain.
5. `test_controls_d7`: 11 altered certificates rejected, 2 unaltered components pass, a perturbed (P) and a perturbed (T) component rejected. Ends `ALL CONTROLS BEHAVED`.
6. `test_digest_controls_d7`: alters one recorded checker digest or one flag at a time and requires rejection. It has an unaltered twin for each case. Ends `ALL DIGEST CONTROLS BEHAVED`.

The checker refuses an `NDEBUG` build, a non-empty output directory without `--resume`, and, in the endpoint step, any receipt with reused components other than in the fast tier.

### Quick and fast tiers of D7

The shipped receipt and the six shipped component records of the fast tier were written by the Python checker of the earlier versions of this package, so they carry the SHA-256 of that checker, `b3300575cfdc121988dd839f19ad8c8293bcbee53ea7da1c7e6d2604161d1c28`. The file is no longer shipped. The digest is a constant in `verify/cpp/D7/earlier_verifier.hpp`, and only three flags use it:

- `verify_d7 --accept-shipped-records`: `--resume` may also reuse records stamped with that digest. The fast tier passes it.
- `endpoint_d7 --receipt-from-earlier-verifier`: the receipt must carry that digest. The quick tier passes it.
- `endpoint_d7 --seeded-from-earlier-verifier`: the six seeded records, and only those, must carry that digest. The fast tier passes it.

Without these flags the programs accept only the current D7 verifier identity. It hashes a versioned list of source paths and digests covering the verifier and its shared numerical implementation, including the D5 Bernstein converter. The compiled digests are checked against the files on disk. The endpoint independently fixes the publication ceiling at `7968534799/25000000000`.

## Port from Python

Earlier versions of this package shipped Python checkers, and the C++ was ported from them function by function. The C++ gave the same exact bounds, the same box, block and component counts, the same proof-relevant output records and the same verdict on every negative control. It is a port, not an independent derivation. A pass of both showed that no result depends on the behavior of CPython, NumPy or python-flint. It did not test the mathematics, which both implemented the same way.

These are the places where the C++ does not do what the Python did. On the shipped files the verdicts were the same. Item 8 lists the inputs on which the C++ is stricter.

1. Quadrature in regression tests. The D5 and D6 certificate controls and the D7 geometry test use rigorous Arb integrals (`acb_calc_integrate`) where the Python used SciPy `quad` and `tplquad` and mpmath. The inequalities and tolerances are the Python's, and each enclosure contains the value the Python test accepted. Some numbers printed by the D7 geometry test differ, and the D6 certificate control log has no SciPy `IntegrationWarning` lines.
2. Linear algebra and special functions in the D7 geometry test. A rigorous Arb Cholesky test that M + eps I is positive definite replaces LAPACK `eigvalsh`. It states what the Python test stated, that the smallest eigenvalue exceeds -eps. The "min eig" values printed come from a double-precision Jacobi iteration and are informational. NumPy's Gauss-Legendre rule becomes the same rule with Arb nodes and weights, and mpmath's Gegenbauer function becomes `arb_hypgeom_gegenbauer_c`.
3. Random samples. A fixed file, `verify/cpp/data/d7_geometry_samples.json`, replaces NumPy's random stream. It holds the 14 points and the 40 x 7 point set that `np.random.default_rng(7)` drew, as hex bit patterns. They were generated from NumPy and compared with its stream before the Python was removed.
4. Stripped assertions. The Python checkers refused `python -O`. The C++ programs refuse a build with `NDEBUG`, and the message names it. No proof check uses `assert`. Some messages and control names still say "Python -O"; they are the strings of the original controls.
5. Python-only mechanisms. The Python edited the (P) depth constant in the syntax tree and hashed the syntax tree of some functions. In the C++ the depth is a parameter (`pair_max_depth`) and the tree checks became types in function signatures. The records carry a text field `extension` where the Python records had tree hashes.
6. Hashes of sources. Fresh D5 and D6 receipts identify their dimension-specific source. Fresh D7 receipts identify the combined source manifest described above. Historical D7 receipts retain the earlier digest and are accepted only in the explicitly weaker tiers.
7. Dead workers. A D7 worker that dies is a failure (exit 1, no receipt). The Python pool could wait forever.
8. Input format. The C++ rejects JSON text in UTF-16 or UTF-32, which the Python decoded. It rejects nesting deeper than 10,000 levels. Both rejected an integer field beyond 64 bits, with different messages. The C++ also rejects `1.0` or `true` where an integer is expected, which the Python accepted because `1.0 == 1 == True`. That concerns the `path` entries of the D5 partition leaves and the component indices of D7 `--resume` records (the C++ reruns such a component instead of reusing it). No shipped file has such a value.
9. Messages. When both implementations rejected, the exception class and text of errors that come from the implementation (a wrong type, a missing key) could differ. The exit code was the same. The `repr` of a string with non-ASCII characters in a message approximates Python's table of printable characters.
10. Unreachable. A negative float raised to a non-integer power raises `ValueError` where CPython returns a complex number. No checker path reaches it.

## Tests

`verify/cpp/tests/` holds the tests that need no driver run. Run from this folder, after the build:

```sh
sh verify/cpp/tests/run_tests.sh WORKDIR
```

Each step prints PASS or FAIL. There are three kinds:

- Differential unit tests. `tests/data/` holds inputs and exact outputs recorded from the Python checkers of the earlier versions: 533 KB for the shared layer, 403 KB for D5, 690 KB for D6, 815 KB for D7 and 281 KB for the D7 endpoint helpers. The C++ functions must reproduce every output: exact rationals as strings, binary64 values by bit pattern, Arb balls by exact midpoint and radius, errors by class and message. The files are small samples of the larger sets that were run when the checkers were ported, and the whole-component and whole-certificate cases of D7 were too large to ship.
- Negative controls that read only the package: the guard, the run-time environment, the NaN core, the certificate controls of D5 and D6, the D6 endpoint transport, the D7 controls and the D7 geometry test.
- The `NDEBUG` builds of the guard, the D7 verifier and the two global-passage checkers must refuse.

The (T) domain controls, the endpoint controls and the replays run inside the drivers. `tests/fresh_copy_run.sh` runs the drivers from a fresh copy of the package in an empty environment and checks that no file of the copy changed:

```sh
sh verify/cpp/tests/fresh_copy_run.sh WORKDIR d5,d6,d7-fast 2
```

## Proof chain

Each step of the paper's argument, and what checks it. "Written" means a proof in the paper, not a program. Names without a path are programs in `verify/cpp/bin`; the sources are in `verify/cpp/D5`, `D6`, `D7`, `replay`, `controls` and `common`.

| Paper step | D5 and D6 | D7 |
|---|---|---|
| Truncated cells and passage to all packings (Lemma 2.1, Proposition 2.2) | written; the constants 3^n - 1 and R < 2 by `check_d5_global_passage` and `check_d6_global_passage` inside the replay | written; `check_d7_global_passage` (step 2 and inside step 4) |
| Caps, pair overlaps, their monotonicity, Bonferroni, triple threshold, triple-overlap bounds (Sections 3 to 5) | written; numerical regressions in `test_d5_bonferroni` and `test_d6_bonferroni` inside the replay | written; numerical regressions in `test_geometry_d7` (step 1) |
| Two- and three-point positivity (Lemmas 6.1, 6.2) | cited (Schoenberg, Schur, Bachoc-Vallentin) | same; `test_geometry_d7` samples it |
| PSD of every block | exact LDL^T in `D5/d5.cpp` and `D6/d6.cpp` (stage `full_proof` or `complete_proof`); characteristic polynomial in `check_endpoint` | exact LDL^T in `D7/d7.cpp` (step 3); characteristic polynomial in `endpoint_d7` (step 4) |
| Structural hypotheses of Theorem 6.3 (R, shells, s_{m-1} >= d_3(R), b_{m+1} >= 2R) | the checker; again in `check_endpoint` | the checker |
| Conditions (D) and (P) | `D5/d5.cpp`, `D6/d6.cpp`, run fresh by `verify_stages_transfer` | the checker, 48 (P) components |
| Polynomial lemma (Section 7) | `common/polylemma.cpp` and `verify/D5/polynomial_core.cpp`; inputs rebound by `replay/polymeta.cpp` and `check_endpoint` | not used |
| Condition (T) | D5: 858 leaves (`replay/canon5.cpp`), cover rechecked by `audit_t_components5` and twice by `check_endpoint` (the replay's tree check, and its own volume and disjointness check); D6: `run_monolithic_t_d6` | the checker, 3,456 (T) components; tiling rechecked by `endpoint_d7` |
| (T) result belongs to this certificate | `verify_stages_transfer` (exact T inputs, five altered inputs refused); `check_endpoint` | worker hashes in every record, checked by the checker and by `endpoint_d7` |
| Density arithmetic (proof of Theorem 1.1) | the checker; 400-bit Arb in `check_endpoint` | the checker; 400-bit Arb in `endpoint_d7` |
| No skipped segment, rectangle or shell | 17 domain controls in the replay; `t_domain_controls` | P and T mutation controls in `test_controls_d7`; tiling in `endpoint_d7` |
| Rounding analysis (Section 9) and run-time environment | written; environment checked at run time; `test_environment`, `test_nan_core`, `test_guard` | written; same run-time checks (shared code) |

Every program step above ran from a fresh copy of this folder.

## What is and is not independently checked

- Machine-checked by these programs: PSD of all blocks, (D), (P), (T), the polynomial lemma (D5, D6), the D5 cover, the D7 component partition (by the checker and again by `endpoint_d7`), the binding of (T) to the certificate, the density inequality and the controls.
- D7 only: an AI audit reran the full D7 check, with the Python checker, from a frozen copy with identical counts and identical records for all 3,504 components, and a second AI model wrote an independent D7 checker (exact rational Taylor models and Arb, no shared code) that covered (D), (P) and (T) with no failure. Neither is human review.
- The C++ checkers are a port of the Python checkers that earlier versions shipped. The two share the certificates, the pinned polynomial core and the written proofs. The Python checkers are gone, so a reader can no longer run both. A pass of both was not an independent derivation.
- Trusted software: FLINT with GMP and MPFR, a C++17 compiler (and for D5 and D6 the same compiler at run time for the polynomial core), and the C library.
- Written, not machine-checked: the geometry (truncated cells, passage to all packings, cap and pair formulas and monotonicity, Bonferroni, the triple threshold, the triple-overlap bounds), the master inequality, the polynomial lemma's role in (T), and the rounding-error analysis. They are in the paper.
- Cited: Schoenberg's theorem, the Schur product theorem and Bachoc-Vallentin three-point positivity.
- Sampled, not exhaustive: audits recomputed the Bernstein coefficients of 1,000 (P) boxes per dimension and samples of (T) and polynomial-lemma boxes in exact rationals, and compared the triple-overlap bounds with quadrature at sampled points. The unsampled boxes rest on the written rounding analysis.
- Not done: independent human review; Lean formalization; a run on Linux.

## History of the package

The checkers started as copies of those that passed the 2026-11-25 verification, with the corrections of three audits on 2026-11-26:

- the polynomial-cap guard (the cap at zero in (T) is reachable only after the polynomial lemma passed in the same process for exactly these blocks; stripped assertions are refused);
- run-time checks of rounding mode and gradual underflow on every Bernstein operation;
- a C++ core that returns +inf on nonfinite entries and checks gradual underflow.

Changes of 2026-11-27, after the first full runs: the one-command driver for D5 and D6; the endpoint consumer gained a second D5 cover check by exact volumes and disjoint interiors, sharing no code with the replay, and for D7 the expected partition and box counts and, after a full run, a reread of every component record. No checker, certificate or acceptance rule changed; the consumers only gained checks.

Changes of 2026-11-28: the regression tests stopped writing bytecode into the package. The global-passage checkers no longer compare the claim with earlier published bounds and no longer write those comparisons; those checks were not part of the proof. The drivers run steps in parallel (the controls beside the replay, the D6 (T) traversal beside PSD, (D) and (P), the D5 workers on a shared queue); no checker, certificate, partition or acceptance rule changed. The D7 driver gained the fast tier, and `data/D7/heavy-components-2026-11-27/` holds the six records it reuses.

D7 files come from the author's package of 2026-11-27. The Python checker and the certificate were byte-identical to the files named in the author's receipt. The receipt in `data/D7/` is a reformatted copy with path prefixes replaced.

Changes of 2026-11-29: `verify/cpp/` was added (the C++ port), and later that day the Python checkers, drivers, controls and Python tests were removed, with the Linux changes listed under [Platforms](#platforms). No certificate, partition, receipt or pinned `polynomial_core.cpp` changed. The record `data/D7/endpoint-2026-11-27.json` was removed afterwards, because no step reads it.
