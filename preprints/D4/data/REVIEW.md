# Verification of the finite volume inequality in dimension four

**Scope.** The [preprint](../sphere-packing-dimension-4.pdf) treats every packing of congruent balls in four dimensions. The conclusion is $\pi^2/16$ for upper packing density and $1/8$ for the number of unit ball centres per unit volume. The equality classification applies to periodic packings. The proof combines written arguments with exact and interval checks.

## What was reviewed

The original calculation and the accompanying argument were frozen as revision r1 on December 13, 2026 UTC. Eight groups of numerical and exact checks passed. Two internal AI readers reviewed that revision separately. Both checked the argument against the recorded runs and carried out individual calculations and structural tests. Neither performed another complete numerical replay. Additional AI readers examined four-site quadrature and derivatives, five-site direct and determinant values, and the thin and derivative tests. No external peer review is claimed.

The standalone package uses relative paths, a fresh workspace, compressed inputs and a unified check of the two numerical walks. It needs no search runs. A further internal AI review examined the December 13 preprint. It checked the combinatorial partitions and selected calculations. It did not repeat the full numerical check.

The December 14 revision responds to that review. It keeps the theorem and all 72 witness files unchanged. It revises the text, the guarded builds and the regression tests. This folder holds the December 14 checker sources. The December 13 sources are not included. The checks below identify the two executions separately.

## Reference totals

Use [the instructions](README.md#check-the-proof) and a fresh directory. A completed full run must reach every row. The theorem also uses written proofs, in particular the sector partition, minimum argument, enclosure derivations and passage to arbitrary packings.

| Group | What to look for | Output in a successful run |
|---|---|---|
| Geometry | Lower cell signs, 78-site cap, exact-mass comparisons, tangent form, physical controls | `geometry.txt` and 6 event records |
| Angular identity | 127 positive definite matrices, 490 frames, ordered unions of sizes 0 to 4 and 74,613 quartet coefficients | `kissing.txt` and 1 event |
| Near contacts | Pairing and harmonic upper and exterior lower estimates with the same five prices | `low.txt` and 8 events |
| Dispersion and marks | Two expansions, 1,013 matrices, 223,839 coefficients and 26 budget fields | `joint.txt` and 2 events |
| Arithmetic and domains | Strict builds, instruction scans, exception controls, exact algebra, 275,473 four-site exclusions and 796,201 whole value boxes | `build.json` and `run.log` |
| Four sites | Recomputed word and index, 4,096 roots, 12,242,616 decisions, 424 face restrictions and 548 roots with underflow | 128 files under `four/` and two reader results |
| Five sites | 41,959 retained roots, 42,952 task prefixes, 16,888,790 records, no failed signs | 1,084 files under `five/` |
| Five-site coverage | Both independent readings, 1,153,730 residual intervals, 3,155,341,352 bytes of traversal | Counts and digests in the same unit files and `result.json` |

The geometry and count tests are described in [LOCAL.md](LOCAL.md). The guarded numerical work and the readers use separate C++ sources. Each four-site chunk has to reproduce its exact bytes. Each five-site unit has to reproduce the recorded numerical predicates and agree with the readers on its explicit boxes, residual determinant intervals and traversal bytes. The masks and interval choices come from the common input, with each selected interval checked numerically. The driver checks each unit as it goes. It does not store a second copy of the expanded forest.

## Arithmetic environment

Use the versions in the [requirements](README.md#requirements). The revised build uses `-fno-fast-math -ffp-model=strict -ffp-contract=off` for every guarded translation unit and treats compiler warnings as errors. The [build checker](verify/build.py) checks the instruction order in a small multiplication test, scans the entire text sections of both workers for fused operations and checks selected call sites against the clear and read of the exception flags. It also compares the images with the strict reference builds. The [exception audit](EXCEPTIONS.md) gives the original and revised digests, instruction counts, control flow and library checks.

The ordinary exception check assumes that guarded arithmetic executes after the clear and before the read in the same thread, and that intervening calls preserve the floating-point environment and raised flags. A scan for fused instructions alone cannot establish this. The negative controls generate invalid operation, division by zero and overflow immediately after the clear. Each must trigger rejection after real work. Gradual underflow is allowed. The four-site driver compares the decision bytes, the other index fields and then each root's underflow bit separately. A change in any one of them fails the reference comparison.

The binary check does not identify every dynamic library. Inspect the linked libraries with `otool -L runs/full/bin/guard4` and compare them with the [reference versions](README.md#requirements). A different build or numerical library needs a fresh assessment of the corresponding assumptions.

The active remainder floor is `0x1p-250` in both polynomial engines. The arctangent proof allows rounding in both the index and the subtraction. The [arithmetic probe](verify/math/probe.cpp) checks 3,176 enclosures against Arb, exercises the rounded transition at the first table boundary and rejects a two-thread FLINT setting before quadrature. The [five-site controls](verify/math/helpers.cpp) check the lower radius endpoint at the regular simplex, invalid interval counts and unsorted valid intervals. These are diagnostics. The enclosure proofs still use §§9 and 10 of the paper.

## Standalone replay

### Original build, December 13

The first packaging test caught a missing rational constructor import in the isolated radial check. After fixing the import and the module-relative path, we ran the full check in a fresh local clone. The inputs and checker files matched the original manifest. Both guarded executables matched the original images.

On December 13, 2026 UTC, all eight groups passed in 2,247.94 seconds with four workers on the reference machine. The run reproduced all 12,242,616 four-site decisions and 16,888,790 five-site records. The four-site readers passed and both five-site readers checked all 1,084 units. The driver and its child exited zero. The driver reported

```text
PASS_D4_FULL groups=8 manifest=dcf95afa2416e3e4dd3020568a982c0a2a776e76607c8eb36ca9900e25e93174
```

This line identifies the December 13 inputs and checker sources. The strict build has a different [manifest](SHA256SUMS).

### Strict build, December 14

On December 14, 2026 UTC, the [full check](README.md#check-the-proof) passed all eight groups in a fresh output directory on the reference M2 Pro. The driver and its child exited zero after 3,785.24 seconds with four workers. Other computations shared the machine, so the two elapsed times do not measure the cost of strict compilation. The driver reported

```text
PASS_D4_FULL groups=8 manifest=4b6871b421910bbec3b0910bb70e54a13bf38287c1d4a711ae826ff05723aac2
```

Later that day we ran the full check again from a separate copy of the files in this folder. All eight groups passed in 3,199.39 seconds with four workers and the driver printed the same line.

Both guarded executables matched the [strict reference images](EXCEPTIONS.md#reference-images). For the first of these two runs we compared the 72 witness entries in the two manifests, checked each run's terminal status, executable digests and local event records, then compared the cell results.

| Comparison | Result |
|---|---|
| Four-site decisions | All 128 chunks matched the same 12,242,616 bytes. |
| Four-site index | All 4,096 rows matched, including every minimum, signature and count. |
| Underflow | The same 548 roots raised the flag. No bit changed. |
| Five-site predicates | All 16,888,790 records passed in both builds. Every unit had the same counts, including 1,616,988 calls and 5,079,396 selected intervals in total. |
| Five-site coverage | All 1,084 units matched the same traversal digests. Each run compared the numerical traversal with the first reader byte for byte and checked it with the second reader. |

An altered decision byte, an altered index field and a changed underflow bit triggered three distinct failures in separate tests. The [mask regression](../audit/check_masks.py) for §11.3 also passed on the strict full build. For all 24 permutations of a four-interval call, updating the mask to preserve the selected intervals preserved the traversal. In the 18 cases where the old mask selected different intervals, both readers and the numerical worker rejected the altered record.

### Deliberate errors on every input

On December 14, 2026 UTC, two workers completed the [full exception diagnostic](EXCEPTIONS.md#testing-every-root-and-unit) in 14,352.27 seconds. The controller and driver exited zero. Each of the 4,096 roots and 1,084 units ran three times, once with each fatal exception raised just after the clear. **All 15,540 trials rejected at the final flag test.** Every four-site underflow bit and every five-site predicate count agreed with the expected value. This tests detection of a known error. The next check addresses the possibility of losing a flag during the calculation.

### Repeating the covers with hardware traps

On December 14, 2026 UTC, both covers passed a second complete numerical check with [synchronous traps](EXCEPTIONS.md#synchronous-exceptions). Two workers took 5,299.00 seconds. Six deliberate operations triggered immediate hardware exceptions in the controls. The numerical traversals then finished without any fatal trap. Every four-site decision and index row, all five-site predicate counts and the complete traversal comparisons agreed with the strict run. The [path check](EXCEPTIONS.md#checking-the-branches) passed for all three pairs of images.

This check uses the same enclosure algorithms and witnesses. It relies on the trap setting remaining active and the hardware interrupting the offending instruction. In this execution a later clearance of the flag could not hide such a trap. Both runs still require the arithmetic and library contracts of §10.1.

### Comparing saved results

The [complete audit instructions](../audit/README.md#complete-audits) include a [comparison program](../audit/check_replays.py). It checks all eight groups in a finished strict run, each of the 128 four-site chunks and 1,084 five-site units in both runs, and every root and unit in the deliberate-error log. The program reads saved results. The numerical workers must first recompute the signs.
