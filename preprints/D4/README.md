# A global sphere-packing upper bound in dimension four

**Verified upper bound: `0.627861660809877` for all four-dimensional packings.** The 17-branch certificate proves a pointwise bound on the cropped cell. The final step uses the exterior fraction of a regular simplex flag to bound the entire cell. The 29-row replay on 29 November 2026 verified the cropped input; it predates the exterior step.

Step 26 treats `data/uniform-a22.json` as seven **claims**, not evidence. Run `verify/cpp/slack/bin/check_d4_slack --uniform-floors` for the focused check after building. The full driver requires these checks as part of step 26. Three pair inequalities use a local derivative proof and the ordinary Bernstein checker on the rest of the closed domain. Four triple inequalities use a full subdivision of the angular root box. At each node the checker bounds the residual and the Gram determinant by same-degree Bernstein coefficients rounded upward on a `2^-96` grid. If one nonnegative multiplier makes the coefficientwise sum of the residual and the multiplier times the determinant nonpositive, the residual is nonpositive wherever the determinant is nonnegative. Otherwise the box is split or rejected. The checker derives the incremental credit with exact multiplicities, after checking the pair credit already spent. Neither of the old precision-run receipts supplies this gain.

The bound is strict and covers every packing of congruent balls in R^4, periodic or not. The quotient (pi^2/2)/(9 pi^2/8 - L) for the explicit rational cap bound L begins `0.628071145232133092342429`. Evaluating the last cap volume directly instead gives `0.628071145232133092300428`. Both are below the cropped ceiling `b=0.628071145232134`, not the full-cell ceiling. The regular-flag exterior fraction exceeds `p0=0.0003335361349548564`; the final bound is `b(1-p0)<0.627861660809877`. The claim is not that D4 (density pi^2/16 = 0.616850...) is optimal.

Evidence level: computer assisted. The proof combines written arguments with exact rational, interval and checked-SAT computations. It has not been checked in a proof assistant or by an independent human reviewer. See [What is and is not verified](#what-is-and-is-not-verified).

The earlier version of this folder proved 0.628105085431; that bound remains true and is weaker.

## Method

The [November 30 full replay](data/flag-full-replay.json) passed all 30 rows including the exterior endpoint. The [review record](REVIEW.md) distinguishes this run from the independent AI review and the earlier cropped-cell replay.

Use unit balls, so centres are at least 2 apart and a D4 Voronoi cell has volume 8. Cut each Voronoi cell with the ball of radius R = sqrt(3/2) about its centre. Inside that ball no three neighbour caps meet, so the truncated cell has volume exactly 9 pi^2/8 - U(Y), where U(Y) is the volume of the union of the caps cut by the set Y of other centres within sqrt 6. If U(Y) <= L for every possible Y, the density is at most (pi^2/2)/(9 pi^2/8 - L). This framework is from Bhattacharjee et al., arXiv:2609.25120.

We bound U(Y) with a split into 17 branches on the number M of centres within sqrt 6 and their sorted distances. Two-point radial kernels and 38 typed three-point certificates bound most branches. The binding branch has M = 26: the 26th centre is beyond 2.30 and is deleted at the cost of one cap, and 25 compact centres remain, 22 of them within 2.0161. For those 25 centres we keep part of the pair and triple slack that the typed certificate proof throws away. One part of the kept slack is a payment that depends on the graph on the 22 near centres in which two centres are adjacent when the angle between their directions is at most 90 degrees. The payment is an affine function of its numbers of edges, wedges and triangles. A graph census shows that the payment is at least its value at (61, 285, 13). Exactly 23 cheaper degree profiles survive the general census rules, and each is excluded by a hand proof, integer Farkas certificates or checked SAT refutations.

The paper also gives a direct check for graphs realized by near directions in four dimensions. A positive semidefinite polynomial forces at least 73 edges. Combined with degree and triangle counts, that yields a payment greater than `0.00003802`, enough for the published prefix without classifying the abstract graphs. The full driver still checks the census.

| Centres within sqrt 6 | Largest branch value (rounded) | Source |
|---|---:|---|
| M <= 23 | 3.196161 | 23 S(2), elementary |
| 24 | 3.235783 | radial kernel OS24_far |
| 25 | 3.241022 | radial kernel OS24_far |
| **26** | **3.246230** | 25 compact centres with slack floors and graph payment, plus one far cap (binding) |
| 27 | 3.246173 | deletion or the sixth radial kernel, with the same 25-centre bounds |
| 28 | 3.241008 | radial kernel OS24_far |
| >= 29 | 3.205470 | radial kernel OS29 |

So L = 3.24622978067..., and every truncated cell has volume at least 7.857075170553. No kissing-stability theorem and no outside certificate is used.

## Contents

See [the exterior proof review and negative controls](REVIEW.md) for what was independently checked and what the full driver must establish.

- [paper.pdf](paper.pdf): the preprint, with the written proofs, the case split, the graph lemmas and a precise statement of what each computation certifies.
- [data/](data):
  - `order_stat/`: the five radial kernels of degree (12, 4). One of them, `CC27_mid`, served the earlier version and no longer enters any branch value; it is still checked in step 1.
  - `families/`: the 38 typed three-point certificates of G25w and F27b.
  - `recorded.json`: the exact levels of a full run of those 43 certificates.
  - `radial_blend/CC27_D16_r5_blend30.json`: the sixth radial kernel, degree (16, 5), theta = 31801/200000.
  - `v36-endpoint.json`: the expected output of the second cropped-cell assembly.
  - `flag-endpoint.json`: the expected output of the exterior calculation, with exact rational bounds and the series cutoff.
- [verify/](verify):
  - `cpp/`: the checkers, written in C++. `build.sh` builds them. `common/` is the shared code, and `common.sha256` lists the SHA-256 digests of its files. `d4base/` holds steps 1 to 5, `graph/` steps 6 to 25, `slack/` step 26, and `driver/` the program that runs all 27 steps. Each of the four folders has its own README. `buildenv.sh` is the setup that the build and test scripts share.
  - `graph/`: the data of the graph exclusions and the final assembly. It mirrors the layout of the research tree (`graph/work/active/...` and `graph/work/completed/...`) so that the checkers find their inputs at the original relative paths. It holds the census transcript, the branch table, the integer certificates, the receipts that the final checker consumes, and the written proofs: `CENSUS-PROOFS.md` (the triangle table, the context generation, the native enumerator and all 20 census rules, with pointers to the rule proofs), `MATCHING.md`, `CENSUS-RULES.md` (the 26 November audit of the rules) and `D4/{ANALYTIC,K2,SHAPES,Q11}.md` under `graph/work/active/g-a74ebb3957e4/`, and the proofs of the census rules and seeds (`*_PROOF.md` and similar) under `graph/work/completed/2026-11-25-checkpoint8-verification/input/continuation_20261124/`.
  - `graph/work/completed/2026-11-24-optimization-audit/d4resume/proof/`: the source of the slack floors behind prefix entry 22. It holds the 438 files (6.4 MB) that the three slack-floor stages and the prefix assembly of the November 24 replay read, plus that replay's three stage results. The checkout prefix in recorded paths is written as `<repo>/`.

Earlier versions of this folder also shipped Python checkers (`verify/run_all.py` and the checkers it started), the Python producer scripts inside `verify/graph`, and the search scripts that found the radial kernels and the typed constants. The C++ checkers were ported from the Python checkers and tested against them. The Python files were removed on 29 November 2026. [What changed when the Python was removed](#what-changed-when-the-python-was-removed) lists each check that depended on one of them. The search scripts are not part of the proof and are no longer shipped: a certificate counts only after the checkers accept it.

## Requirements

- A C++17 compiler. Tested with Apple clang on arm64 (macOS). GCC 11 or newer should work and was compile-checked only (see [Linux](#linux)). Set `CXX` to choose the compiler.
- FLINT 3 with Arb, GMP and MPFR, with headers. Tested with FLINT 3.6.0, GMP 6.3.0 and MPFR 4.2.2. The build scripts look for FLINT in `FLINT_PREFIX`, then through `pkg-config`, then under `/opt/homebrew`, `/usr/local` and `/usr`, in that order.
- liblzma with headers (`xz` in Homebrew, `liblzma-dev` on Debian). Step 22 reads xz-compressed data files.
- For steps 21, 22 and 25: the SAT solver `cadical` on PATH (tested with CaDiCaL 3.0.1, [arminbiere/cadical](https://github.com/arminbiere/cadical)) and the proof checker `drat-trim` ([marijnheule/drat-trim](https://github.com/marijnheule/drat-trim), tested with the version of 21 April 2024, built with `cc -O2 -o drat-trim drat-trim.c`), given by `DRAT_TRIM=/path/to/drat-trim` or on PATH. For a DRAT refutation, the solver must report UNSAT and exit 20, and the proof checker must report `s VERIFIED` and exit normally with code zero. An empty clause already in the input can instead be checked directly as an exact contradiction. For a satisfiable control, the solver must exit 10 and its assignment must satisfy every input clause.
- For steps 24 and 25: a C++ compiler at run time, `CXX` if set, otherwise `g++`, `c++` or `clang++` on `PATH`. These steps compile shipped C++ files.
- POSIX `sh` and the usual tools (`cp`, `find`, `sort`, `sed`, `awk`) for the build and test scripts. The scripts hash files with `sha256sum`, `shasum` or `openssl`, whichever exists.

No Python is needed. All mathematical inputs are in this folder. The checkers also use the installed toolchain and an external working directory; they do not write back into the package.

## Build

```sh
sh verify/cpp/build.sh
```

It builds `graph/bin/d4graph`, `graph/bin/libd4graph.a`, the programs in `d4base/bin/`, `slack/bin/check_d4_slack` and `driver/bin/d4_run_all`, in that order, and ends with `BUILD ALL OK`. The flags are `-std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra -Wpedantic -Wshadow`, with `-Werror` added for clang (set `WERROR=1` to add it for GCC). They give strict IEEE binary64 arithmetic, with no fast-math and no fused multiply-add. Do not define `NDEBUG`. The programs refuse such a build, and no proof check is an `assert`.

The build writes only into the `bin/` folders under `verify/cpp/`. The checkers write nothing into the package.

## Rerun

Run everything from this folder. `OUT` must be a new folder outside the package.

```sh
DRAT_TRIM=/path/to/drat-trim verify/cpp/driver/bin/d4_run_all --out /tmp/d4-check --jobs 4
```

The driver prints one line per step as the step ends and finishes with `D4_PACKAGE_CHECK_PASS` (exit 0). Logs are in `OUT/logs/`, a summary in `OUT/summary.json`. This full run is what "verified" means for this folder. A row whose program is missing counts as failed. A failed run ends with `D4_PACKAGE_CHECK_FAIL` and exit 1.

The driver runs steps side by side, at most `--jobs` cores at a time (default 4; `--jobs 1` runs them one after another). Every step is its own process with the command of the table below. Step 3 reads the outputs of steps 1 and 2. Step 26 reads the output of step 1. Step 27 waits for the crop link and the two cropped assemblies (3, 4 and 5); the driver still requires all graph and slack rows to pass. Step 1 uses `--workers` processes (default 2) and step 26 runs its three stages at once. Step 21 runs as four processes over disjoint groups of its 15 claims (`21a` to `21d` in the output). The driver checks that the groups are exactly the 15 claims that step 21 runs by default, and all four must pass.

| Option | Meaning |
|---|---|
| `--out OUT` | Required. A new folder outside the package. |
| `--jobs N` | Cores used at a time. Default 4. |
| `--workers W` | Worker processes of step 1. Default 2, and never more than `--jobs`. |
| `--quick` | Skip the nine long steps. The run ends with `D4_PACKAGE_QUICK_CHECK_PASS` and a line that lists what was not checked. It does not verify the bound. |
| `--second-checker` | Step 25 also replays its nine fresh SAT proofs with a forward RUP checker after drat-trim has verified them. It is not needed for a pass: drat-trim is the proof checker of this package. |

Both `--option value` and `--option=value` work. The exit status is 0 on a pass, 1 on a failed row or an invalid `OUT`, `--jobs` or `--workers`, and 2 on an unknown or malformed option.

Two tiers:

| Tier | Command | Ends with | Checks | Does not check |
|---|---|---|---|---|
| Full | `d4_run_all --out OUT` | `D4_PACKAGE_CHECK_PASS` | all 27 steps | |
| Quick | `d4_run_all --out OUT --quick` | `D4_PACKAGE_QUICK_CHECK_PASS` and a line that lists what was not checked | steps 4 to 18, 23, 24: the final arithmetic from the branch table, the census enumeration and classification, the triangle tables from their seeds, the catalogue, the E = 62 and W286 covers, the short exclusions, the two-anchor bank, W280 and W281 | the 43 base certificates and the sixth kernel (1, 2), their link to the branch table (3), the three- and four-anchor banks (19, 20), the seed values (21), W287 (22), the census rule proofs (25), the slack floors (26) or the dependent full-cell endpoint (27). It does not verify the bound. |

The steps can also be run one by one from this folder. In the last column, `G` is `verify/graph/work/active/g-a74ebb3957e4` and `P` is `verify/graph/work/completed/2026-11-25-checkpoint8-verification`.

| Step | Command | Passes when |
|---|---|---|
| 1. Base certificates | `verify/cpp/d4base/bin/verify_all --out OUT/base --workers 2` | `D4 VERIFICATION: PASS` |
| 2. Sixth radial kernel | `verify/cpp/d4base/bin/verify_order_stat data/radial_blend/CC27_D16_r5_blend30.json OUT/blend.verified.json` | `PASS: kernel and 3 radial bounds hold` |
| 3. Link base to branch table | `verify/cpp/d4base/bin/link_base OUT/base OUT/blend.verified.json` | `D4_BASE_LINK_PASS` |
| 4. Final assembly | `verify/cpp/d4base/bin/check_d4_target` | `D4_COMPLETE_V36_ASSEMBLY_PASS`, 23 closed, strict ceiling `0.628071145232134` |
| 5. Second final assembly | `verify/cpp/d4base/bin/current_d4` | output equals `data/v36-endpoint.json` |
| 6. Census window, short exclusions | `verify/cpp/graph/bin/d4graph step06` | output equals `G/D4/reconstruction.json` |
| 7. Census survivors | `d4graph step07` | output equals `P/frontier.json` |
| 8. Census with 20 rules | `d4graph step08` | `D4_REDUCED_RULE_CENSUS_PASS`, 23 below target, 5 ties |
| 9. Triangle tables | `d4graph step09` | `D4_TRIANGLE_TABLES_FROM_SEEDS_PASS` |
| 10. Free-part catalogue | `d4graph step10` | `D4_CATALOG_COMPLETE_INDEPENDENT_PASS`, 10089 extensions |
| 11. E=62 free-part covers | `d4graph step11 --seed 9` | output equals `G/D4/freepart-verified.json` |
| 12. W286 covers | `d4graph step12` | output equals `G/D4/w286-cover.json` |
| 13. Eleventh triangle table | `d4graph step13` | output equals `G/D4/seed11.json` |
| 14. W286 free-part shapes | `d4graph step14` | output equals `G/D4/w286-shapes.json` |
| 15. W286 single free edge | `d4graph step15` | output equals `G/D4/k2-exclusions.json` |
| 16. Two disjoint free edges | `d4graph step16` | `SATURATED_2K2_EXCLUDED` |
| 17. W286 two-anchor bank | `d4graph step17` | `W286_TWO_ANCHOR_PROFILE_REPLAY_PASS` |
| 18. W280 and W281 profiles | `d4graph step18` | `D4_T12_REPLAY_PASS` |
| 19. W286 three-anchor bank | `d4graph step19` | `HIGHER_ANCHOR_REPLAY_PASS anchors=3 representatives=6141 controls=6` |
| 20. W286 four-anchor bank | `d4graph step20` | `HIGHER_ANCHOR_REPLAY_PASS anchors=4 representatives=5813 controls=6` |
| 21. Triangle seeds by SAT | `d4graph step21` | `D4_SEED_RECHECK_PASS`, 15 claims (11 refuted, 4 satisfiable controls) |
| 22. W287 profiles by SAT | `d4graph step22 --work DIR` (`DIR` is the parent of the scratch folder; the default is the system temporary folder) | `D4_W287_REPLAY_PASS` |
| 23. Earlier endpoint | `d4graph step23 4` | strict ceiling `0.628071157312504` (the earlier v32 endpoint) |
| 24. Native census enumeration | `d4graph step24` | `D4_NATIVE_ENUMERATION_REPRODUCED` |
| 25. Census rule proofs | `d4graph step25 [--second-checker]` | `D4_CENSUS_RULE_PROOFS_PASS` |
| 26. Slack floors of entry 22 | `verify/cpp/slack/bin/check_d4_slack --base OUT/base` | `D4_SLACK_FLOORS_PASS` |
| 27. Full-cell endpoint | `verify/cpp/driver/bin/check_flag_exterior` | Exact output equals `data/flag-endpoint.json`; the full driver also requires the cropped proof. |

`d4graph` is `verify/cpp/graph/bin/d4graph`. Each step uses one core, except step 1 (two workers) and step 26 (three stages at once).

Step 27 sums 65,537 nonnegative moment terms (degrees 0 through 65,536) using 256-bit Arb and drops the positive tail. The last multiplication and ceiling comparison are exact rational operations. Historical `data/v36-endpoint.json` is the **cropped** endpoint, not an alternative full-cell receipt.

What each inherited step checks:

1. All 43 base certificates, with exact rational positivity, outward-rounded Bernstein branch and bound and Arb, then the assembly of the earlier 17-branch split and three suites of corrupted inputs (19 radial, 26 typed, 32 assembly) that must be rejected. This reproduces the earlier bound 0.628105085431, whose certificates still supply 13 of the 17 branches.
2. The sixth radial kernel: exact LDL^T positivity, the pair inequality K <= theta Pi on 1,034,229 closed boxes, and three radial bounds.
3. In exact rationals: 13 base branch values and 24 of the 26 prefix entries of the branch table `d4/final.json` equal the values formed from the step 1 receipts; the M = 25 compact branch equals the prefix maximum and the M = 26 compact branch is the prefix maximum plus a 448-bit Arb-checked upper bound for S(2.30); the M = 27 and 28 coupled branches are at least the bound recomputed from the step 2 receipt (deletion or the sixth kernel, for each near count); and with the unrefined bound for prefix entry 23, entry 22 stays the largest and the coupled branches stay below the final M = 26 value. So entry 23 is not needed, and prefix entry 22 is the only table entry that rests on the slack floors.
4. Recomputes the census survivors priced below the target from the retained native transcript, requires exactly 23 profiles with the exact prices and 5 ties, requires an exclusion receipt with a passing status for each (each of these receipts is regenerated or replayed by one of steps 6, 11, 12 and 17 to 22), rejects three malformed censuses, lowers prefix entry 22 by the price increase, recomputes the cap S(2.30) in Arb, checks all 17 denominators positive and the M = 26 compact branch as the strict maximum, and checks the strict decimal.
5. The same assembly with the other closed form of S(2.30).
6. Reruns the census classification, the strict density screen of each of the 23 profiles, the eight short graph exclusions (the low-degree and four-anchor lemmas of the paper) and the graph lemma inputs.
7. Reclassifies the hash-bound native transcript with the census rules and lists every survivor up to the census cutoff.
8. The same classification with 29 of the 49 rules switched off.
9. Rebuilds the unseeded, ninth, tenth and eleventh triangle tables from their seeds alone with a second implementation of the induction. Every seed is a claim of step 21, so no table entry rests on any receipt.
10. Regenerates all one-vertex extensions of the triangle-free catalogue with its own isomorphism search, sharing no code with the producer.
11. to 15. Regenerate the E = 62 free-part covers (five profiles, ninth table), the W286 empty free parts and covers (including the profile with one seven), the eleventh table, the W286 shape groups and stars, and the single-free-edge census. Each output must equal its receipt.
16. The integer steps of the paper's lemma on two disjoint free edges.
17. to 20. Recompute the covers, every relabelling map and every integer certificate of the W280, W281 and W286 profiles, without a solver, run the malformed-certificate controls, and require equality with the receipts. Step 17 also rebuilds the combined two-anchor closure `w286-matching-review-v1` (the receipt step 4 accepts for that profile) and requires all four of its files to equal the shipped ones.
21. Builds new CNF formulas for 11 triangle-floor claims (the 9 seed values and 2 derived floors used in hand proofs), refutes them with CaDiCaL and requires `s VERIFIED` from drat-trim; four controls at sharp values must be satisfiable. It shares no code with the producer's seed builders.
22. Rebuilds the three W287 covers (10, 3949 and 13677 cases) with C++ code that reimplements the producer's proof modules, checks every integer certificate and relabelling map, and rebuilds the six graph formulas; the five residual formulas of the middle profile must agree with a second encoder. Each formula is refuted afresh with CaDiCaL and drat-trim and must have the digest in the receipt. The tenth table comes from step 9, not from the producer's 425 seed refutations.
23. The earlier (v32) endpoint consumer, as a consistency check of the branch table against the archived accepted result. It is not needed for the present bound.
24. Rebuilds `rows.txt` (the 623 (E, W) contexts with their triangle ranges and degree options) with C++ code that reimplements the census producer's context code, from the ninth triangle table, the edge floors and the exact payment weights, recompiles the C++17 enumerator `degrees22.cpp` (its digest is bound to the census receipt) and runs it. Both `rows.txt` and the transcript must equal the shipped census files byte for byte. Steps 4, 7 and 8 then classify that transcript.
25. Checks the mathematics of the proof of each of the 15 census rules that have a computational proof (complete free-part covers, integer Farkas certificates, relabelling maps), with the triangle table the census used for it, plus the two old-table structural rules. The nine SAT formulas inside two of the rules are rebuilt, must equal the shipped formulas byte for byte, and are refuted afresh by CaDiCaL and drat-trim. With `--second-checker` a forward RUP checker (its C++ source ships with the data) also replays the fresh proofs. The other five rules are integer tests inside the classification or have written proofs only (`CENSUS-PROOFS.md`).
26. Runs, at the same time and each in its own process, the three slack-floor stages (`residuals`, `contacts`, `graph-anchor`: outward-rounded branch and bound with Arb lower bounds for the overlap) from the shipped source tree. Each fresh result must equal the stored result and the November 24 replay result field by field, and the latter must have the SHA-256 digests that the census receipt records. It also reruns the replay of the triangle floor (the marked layer of 000 triples with three nonnegative cosines, stored in `sign-5746/full-review-2/result.json`, which the graph-anchor stage and the coefficient t read) and requires equality with that receipt, and requires the certificate copies in the source tree to equal `data/` byte for byte. It recomputes the payment coefficients m, e, w, t and requires them to equal the census weights, compares the 128 stored base receipts that the stages and the assembly read (43 in `canonical-small`, 43 and 42 in the coordinator replay; the tuned `CC27_mid` receipt only enters the unused M = 27 counts) with the fresh step 1 receipts, evaluates the exact prefix assembly at the fresh graph credit, and requires prefix entry 22 of the branch table to equal that value minus the census credit increase.

## What changed when the Python was removed

The C++ checkers were ported from Python files that earlier versions of this folder shipped. Some checks tied a shipped receipt to one of those files by its SHA-256 digest, or compared the C++ with the text of a Python file. A check cannot read a file that is gone. Each case is listed here, with what replaced it. No other check changed.

- Census producer, steps 4, 5, 7, 8 and 24. The receipt `d4/fresh/result.json` records the digest of the census producer (`graph22_v32_census.py`) in `sha256.producer`. The C++ compares that digest with a constant in `graph/src/census.cpp`. It no longer reads the file. Four checks of the producer text are gone: the counting line that the Python hooks, the number of rules in the text (49), their order against the C++ list, and the uniqueness of each rule text. Step 8 keeps one check of its own: every kept rule is one of the 49 kinds in the C++ list.
- Catalogue verifier. The catalogue check returns a receipt that carries the digest of the verifier file (`source_sha256`), and the output of step 11 includes it. The C++ writes the digest that the file had, as a constant in `graph/src/catalog.cpp`, and step 11 still requires its output to equal the shipped receipt `D4/freepart-verified.json`. The output is the same as before.
- Step 22 no longer reads three Python rule files that the receipt names. It still requires the three written proofs that the receipt names.
- Step 25. The 82 producer files were hashed and compared with a table, so that the C++ port would refuse to run against changed text. The table stays in `graph/src/pins25.inc` with the former path and digest of each file, as a record. Nothing reads it. The receipt of the six W288 graphs lists five Python files with their digests in `input_sha256`. The C++ compares each recorded digest with a constant table (`FORMER_W288_INPUTS` in `graph/src/step25.cpp`) and refuses a name that is not in it. The other input of that receipt is a C++ file and is still hashed.
- Step 26. The sealed manifest `MANIFEST.json` records the size and digest of seven Python verifier files of the November 24 package copy. The C++ compares each recorded entry (path, size, digest) with the values that the files had, as constants in `slack/src/fixed.cpp`. It no longer hashes those files. It also no longer compares the hardened `bern.py` stored in the source tree with the file in `verify/truncated_cell/`, because both are gone. The line that step 26 prints about this changed from `PASS 45 certificate copies and the interval primitives equal the package files` to `PASS 45 certificate copies equal the package files`.
- Driver. It no longer reads `check_d4_seeds.py`. It checks that its four step 21 groups are exactly the list of 15 claims in `graph/src/seed_claims.hpp`, which step 21 itself runs by default.
- Stage launch records. The scratch file `launch.json` of a step 26 stage records the C++ command line, where it used to name `portable_stage.py`. Nothing reads it.
- Two outputs still name Python files because they reproduce shipped data: the field `cover_source` of step 12, and the `description` text that `assemble --write-recorded` writes into `recorded.json`. Receipts and logs that mention Python files or digests are historical records and stay as they are.

Each constant comparison has a negative control: a receipt with a changed recorded value must be rejected. They are `verify/cpp/graph/tests/digest_controls.sh` and `verify/cpp/slack/tests/digest_controls.sh`.

## Differences from the earlier Python checkers

None of these changes a verdict on the shipped data.

- The census and the proofs of step 25 are reimplementations of Python text that earlier versions of this folder shipped. The Python ran the rule text of the census (`graph22_v32_census.py`, used by steps 4, 5, 7, 8 and 24) and the proof modules of step 25 as they were. The C++ has its own code for them. While the files were shipped, the C++ refused to run when one of them differed from the text it implements. The Python could accept an edit that did not change what it computed, for example a comment. The C++ did not.
- The C++ reads JSON more strictly. Where the Python needed an integer, the C++ rejects a JSON number written as a float, such as `623.0`, and a `true` or `false` in a dual certificate. It rejects a negative case index, which the Python would count from the end. Where the Python only compared numbers with `==`, both accept equal values. No shipped file triggers these cases.
- The C++ writes no temporary receipts. In Python, step 22 wrote some, and step 25 wrote some and worked in a temporary copy of `verify/graph`. A trace of the Python showed that nothing reads the step 22 receipts and that step 25 reads only the `status` of each result. The C++ does not rebuild the paths and source digests that those receipts carried. It still reads the shipped proof texts and C++ sources that they hash.
- Step 26 uses its own canonical form for graphs. The Python called pynauty to deduplicate graphs with at most nine vertices. The C++ canonical form gives the same isomorphism classes on the core graphs of up to eight vertices and on the 7,665 tagged graphs on nine vertices that the stage uses (checked against pynauty). Every count that the stage reads is the same for any choice of representative.
- Step 26 prints fewer progress lines than the Python stages did, and four functions that the Python rewrote at run time take parameters instead. `verify/cpp/slack/README.md` has the list.
- Error messages show the exception name `Exception` where the Python showed its own exception class. Verdicts and exit codes agreed. The driver logs start with the C++ command line.

## How the C++ was tested

While the Python checkers were in the folder, three kinds of test compared the C++ with them.

- Differential unit tests sent the same inputs to a Python function and its C++ twin. They compared exact rationals as text, binary64 numbers by bit pattern, and Arb balls by exact midpoint and radius.
- End to end tests compared each step with the output of a full Python run, field by field apart from timing.
- Negative controls. Every control and mutation test of the Python gave the same verdict in the C++. Mutated copies of the package also ran through both implementations. A mutation that only the C++ rejected is listed as stricter.

Python is gone, so those comparisons cannot be repeated from this folder. What ships instead:

- Frozen results of the Python checkers as golden files, each under 1 MB: a sample of 658 differential cases for steps 1 to 5 (`verify/cpp/d4base/tests/cases.txt`), 5,403 census rule queries (`verify/cpp/graph/tests/golden/`), and the unit-test output and graph classes of step 26 (`verify/cpp/slack/tests/golden/`). The C++ must reproduce them exactly. The full case sets were larger (46,872 cases for steps 1 to 5, 34,690 of them distinct, 16,207 rule queries, and about 3.6 MB of unit cases for the graph-anchor chain, of which the lines up to 2,000 characters are kept).
- C++ negative controls that need no Python: the control suites that step 1 runs (19 radial, 26 typed and 32 assembly corruptions, with 7 nonfinite and 8 rounding controls) and 4 controls of the floating-point environment check, and the constant-digest controls above.
- Replays of sealed receipts that check themselves: the graph-anchor chain levels, the cubic, rank and profile replays of step 26, and the frontier API test of the census library.
- Fresh-copy scripts: `verify/cpp/driver/tests/fresh_run.sh` builds a copy of the package, runs the driver in a stripped environment and requires the copy to be unchanged afterwards. `verify/cpp/slack/tests/run_slack.sh` and `run_stages.sh` do the same for step 26 and its stages, and `verify/cpp/d4base/tests/run_steps1to5.sh` for steps 1 to 5.

The mutation tests that ran the Python and the C++ on the same damaged copy of the package were removed with the Python. The commands that remain are in the four README files under `verify/cpp/`.

## Floating point and libm

The checkers need IEEE binary64 arithmetic with round-to-nearest-even and gradual underflow. `common/platform.hpp` refuses a build with extended-precision evaluation or fast-math. The programs of steps 1 to 5 and 26 do the binary64 arithmetic. At start, each reads the rounding mode and the flush-to-zero flags from the control register (MXCSR on x86-64, FPCR on AArch64), tests the arithmetic itself, and stops with an error if anything is off. On any other architecture it stops, because it has no register check there. The glibc function `fegetround` reads only the x87 control word on x86-64, so the register read is needed. Controls change the rounding mode and the flush flags and require the check to reject them.

The proof paths call these libm functions. `sqrt` and `fma` are correctly rounded by the standard, and `nextafter`, `ldexp`, `floor` and `fabs` are exact. The functions `acos`, `atan2`, `tan` and `pow` are not correctly rounded, and their last bit can differ between C libraries. They appear in two binary64 prefilters of the order-statistic checker (`Pi_float_fast` and `Pi_grad_float_fast` in `d4base/src/order_stat.cpp`, used by steps 1 and 2). A prefilter only decides which path a box takes. A box closes only when a rigorous bound passes: the outward-rounded binary64 upper bound of K is at most 0, or at most an Arb-derived lower bound for the right side of the pair inequality. So no bound, rational or enclosure that a checker accepts depends on these functions. The counts that the checker records (`closed`, `grad_closed`, `dropped`, `arb_calls`) and `worst_margin` can depend on them, because they record which path closed a box. Step 26 compares the 128 stored base receipts with the fresh ones, counts included. On a platform whose libm differs in the last bit in a way that moves a box, step 26 would reject the fresh receipts. That fails closed. Only the tested platform has run, so this case has not been observed. Arb arithmetic does not call the platform libm.

## Linux

Linux is untested. No Linux machine was available, so nothing here has been compiled or run on one. The source is written to build there, as far as can be checked without one:

- The program finds its own path with `readlink("/proc/self/exe")` on Linux and `_NSGetExecutablePath` on macOS, and the build stops on any other system.
- The floating-point environment check has x86-64 (MXCSR) and AArch64 (FPCR) paths and fails closed elsewhere.
- The build scripts use POSIX `sh`. They find the compiler in `CXX`, FLINT as described above, and add `-pthread` on Linux. They hash with `sha256sum`, `shasum` or `openssl`, and copy with `cp -R`. They use no BSD-only flags.
- Every C++ file of the D4 checkers was compiled with GCC 15 and its libstdc++ on macOS, to look for missing standard includes. All compile without errors, apart from `common/util.cpp`, which Apple's `<spawn.h>` blocks for GCC on macOS only. GCC reports warnings (for example `-Wpedantic` on `__int128` and `-Wshadow` on members). They are not errors, because `-Werror` applies to clang only. Nothing was linked or run with GCC.
- The eight files that call POSIX functions directly include the headers that declare them (`unistd.h`, `fcntl.h`, `sys/wait.h`, `signal.h` and others). Child processes start with `fork` and `execve`, or with `posix_spawn` in the shared code. Scratch folders go under `$TMPDIR`, else `/tmp`. Steps 21, 22 and 25 start `cadical` and `drat-trim`, and steps 24 and 25 start the C++ compiler.

If a Linux build or run fails, or its step 26 rejects a count, the likely causes are in the list above.

## What is and is not verified

Checked from this folder by the commands above:

- every base certificate and the sixth radial kernel;
- the slack floors behind prefix entry 22 and the four payment coefficients, by rerunning their three stages (step 26);
- the link between those certificates, the slack floors and the branch table: 13 branches directly, the two coupled branches through the sixth kernel, the two compact branches as the prefix maximum, prefix entry 22 from the slack floors, and every other prefix entry from the base certificates (entry 23 is shown to be unnecessary);
- the census: the contexts and the native enumeration (step 24), the classification of the transcript (steps 4, 7, 8) and the computational proofs of the census rules (step 25), with a written proof of each of the 20 rules the bound needs in the folder;
- every one of the 23 exclusions: the eight short exclusions, the five E = 62 profiles, the four W286 profiles, the three W280 and W281 profiles and the three W287 profiles, by regeneration, replay and fresh SAT refutations;
- the triangle tables, from SAT-checked seeds alone, and the free-part catalogue;
- the cropped assembly, by two checkers that use different formulas for the cap;
- the exterior-fraction lower sum, strict rational ceiling and agreement with the shipped full-cell endpoint (step 27).

What a reader still trusts. For the slack floors, the census enumeration and classification, the census rule covers and the free-part covers, the checks are reimplementations of the producer's code; they are not independent methods (the catalogue, the seeds and the triangle tables do have independent checks). The slack-floor stages also read about 350 stored JSON receipts of earlier research runs that ship in the source tree, exactly as the November 24 replay did. A provenance audit on 28 November 2026 traced every quantity that enters prefix entry 22 and the four coefficients: each is reproved by one of the stages, or regenerated and compared, or (since that audit) replayed by step 26; the rest of the receipts are job records and consistency inputs. That audit did not reprove each of the 350 receipts one by one. Several graph-side receipts are read for their status only (`job.json` run records, the five-cycle rule receipt in `d4/fresh` that step 18 reads, whose lemma step 25 reproves). The original proof traces of the SAT cases (about 150 MB) are not shipped; every SAT case is refuted afresh instead. The trusted software is listed below.

Independence: an AI audit on 26 November 2026 reran the research-tree parts above, rechecked every SAT refutation with drat-trim, audited the census rule by rule and checked the hand proofs. A second AI audit on 27 November 2026 reran every step above from copies of this folder outside the research tree. Both audits ran the Python checkers. Neither reimplemented the free-part enumeration code or the slack floor computation; those were checked by rerunning the producer's code. The C++ checkers do reimplement every step, including those two. They are a port of the Python, so they are not an independent method. On 29 November 2026 they were built and run in full from a copy of this folder with no Python available, and all 29 rows passed. After the Python files were removed, the same run was repeated from a copy that holds no Python file, with a `python3` stub that always fails first on `PATH`: all 29 rows passed, the stub was never called, and every file of the copy was unchanged by the run. Before the Python was removed, they agreed with it on every output and negative control, apart from the differences listed above. So they guard against errors in the Python code and its libraries, not against a flaw in an algorithm that both share. There has been no independent human review and no proof-assistant verification.

Trusted software: the C++ compiler and standard library, FLINT with Arb, GMP and MPFR, IEEE binary64 arithmetic with round-to-nearest (see [Floating point and libm](#floating-point-and-libm)), CaDiCaL as a proposer only, and drat-trim as the proof checker. No Python, NumPy, python-flint or python-sat is used.

Outside results used: the truncated-cell framework of arXiv:2609.25120 (not peer reviewed; the paper proves the two statements it takes from it), Zykov's theorem on triangles in K6-free graphs, and the regular-simplex flag comparison of Bezdek and Lángi (proved here). No outside certificate or checker is used.

Some receipts under `verify/graph` record the paths of the machine where they were produced, with the checkout prefix written as `<repo>/`. The checkers use only paths relative to this folder. Because of that rewrite, the SHA-256 digests that four W287 receipts record for `seed10.json` and `ninth_seed_rule.json` refer to the original bytes, not the shipped copies; no checker relies on those digests. The three largest W287 dual files are shipped xz-compressed and read transparently by step 22.
