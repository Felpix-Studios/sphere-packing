# Supplementary audits for the D4 proof

These tests accompany [the paper](../sphere-packing-dimension-4.pdf).
The [main checker](../data/README.md#check-the-proof) runs the eight
proof groups. Run the audits separately to check the printed bounds,
the determinant mask convention and the floating-point safeguards.

Use the [same environment](../data/README.md#requirements) as the main
checker. Run the commands below from **`preprints/D4/data`**, the directory
containing `verify/check.py`. Keep the full D4 folder together. The
audits have their own [checksums](SHA256SUMS), so the main proof
[manifest](../data/SHA256SUMS) stays unchanged.

| Program | What it checks |
|---|---|
| [check_radial.py](check_radial.py) | Reconstructs five rational polynomials from the witnesses and checks the printed bounds in [§§7.6 and 7.9](../data/LOCAL.md#which-intervals-enter-the-proof) by Sturm sequences. |
| [check_masks.py](check_masks.py) | Permutes a four-interval call in a temporary copy. Both readers and the numerical worker must accept all 24 equivalent orders and reject all 18 changes of selection. |
| [check_order.py](check_order.py) | Follows [worker branches](../data/EXCEPTIONS.md#checking-the-branches), including the five-site jump table. Two simulated bypasses per executable must fail. |
| [check_flags.py](check_flags.py) | Induces invalid operation, division by zero and overflow just after the worker clears its flags. Each trial must fail at the [final test](../data/EXCEPTIONS.md#testing-every-root-and-unit). |
| [check_traps.py](check_traps.py) | Builds temporary workers with [hardware traps](fatal_traps.hpp), verifies six immediate exceptions and repeats the numerical calculations with [traps enabled](../data/EXCEPTIONS.md#synchronous-exceptions). |

The Sturm check needs only Python 3.14 and the package files. The other
four audits use executables from a successful strict reference build
on Apple Silicon macOS. Use a build you produced yourself. A run marked
`DIFFERENT_BUILD_D4_` does not qualify.

## Short checks

First run the [quick build](../data/README.md#check-the-proof) into
`runs/quick`. The following commands exercise all five audits on that
build. Use a fresh output directory for the trap replay.

```sh
(
    set -e
    (cd ../audit && shasum -a 256 -c SHA256SUMS)
    python -IB ../audit/check_radial.py
    python -IB ../audit/check_masks.py runs/quick
    python -IB ../audit/check_flags.py runs/quick
    python -IB ../audit/check_traps.py runs/quick --out runs/traps-quick
    python -IB ../audit/check_order.py runs/quick runs/traps-quick
)
```

Require exit zero. Look for `PASS_RADIAL`, `PASS_MASKS`, nine rejections
in `PASS_FLAGS`, six immediate exceptions in `PASS_TRAP_CONTROLS` and
four `PASS_ORDER` lines. The short trap replay reports
`PASS_TRAPS decisions=4855 underflow=1 units=1 records=43`.

## Complete audits

Start with a successful [full replay](../data/README.md#check-the-proof)
in `runs/full`. Keep that directory, including its binaries. The two
long checks took about 1½ hours for traps and 4 hours for deliberate
errors with two workers on the reference machine. Each accepts
`--jobs` from 1 to 4. The block below creates a fresh directory and
prints its path so you can inspect the run later.

```sh
(
    set -e
    (cd ../audit && shasum -a 256 -c SHA256SUMS)
    python -IB ../audit/check_replays.py runs/full
    python -IB ../audit/check_radial.py
    python -IB ../audit/check_masks.py runs/full
    out=$(mktemp -d runs/audit.XXXXXX)
    echo "Audit output in $out"
    nice -n 10 python -IB ../audit/check_traps.py runs/full --all --jobs 2 --out "$out/traps"
    python -IB ../audit/check_order.py runs/full "$out/traps"
    nice -n 10 python -IB ../audit/check_flags.py runs/full --all --jobs 2 > "$out/flags.log"
    tail -n 1 "$out/flags.log"
    python -IB ../audit/check_replays.py runs/full --traps "$out/traps" --flags "$out/flags.log"
)
```

Require exit zero and the following totals.

```text
PASS_TRAP_CONTROLS workers=2 immediate=6
PASS_TRAPS decisions=12242616 underflow=548 units=1084 records=16888790
PASS_FLAGS roots=4096 units=1084 rejections=15540
MATCH flags rejections 15540
PASS_REPLAY_COMPARISON
```

The final [comparison](check_replays.py) checks the strict run, the
trapping run and the complete error log against the same witnesses.
It reads saved results, so it cannot establish signs by itself. The
[verification record](../data/REVIEW.md#standalone-replay) also describes
a historical December 13 build. Its two images and the optional
`--original` comparison are unnecessary for these commands.
