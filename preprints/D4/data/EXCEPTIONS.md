# Floating-point exception checks

We inspected the arm64 executables on the [reference host](README.md#requirements)
with Apple Clang 21.0.0 (clang-2100.3.34.2). In all three builds, the workers clear
exception flags before the enclosure arithmetic and read them afterwards.
This is an inspection of specific images. The proof still assumes that the
compiler implements the stated arithmetic and that intervening calls preserve
the rounding mode, gradual underflow and any fatal flags already raised.
The scan for fused instructions alone cannot establish those properties.

## Reference images

The original images are those of the December 13 build.
The strict images use [the revised build options](verify/common.py). The
[trapping images](#synchronous-exceptions) use the same options and
also enable synchronous exceptions. This package builds both the strict
and trapping images. The December 13 images are historical comparisons.
Offsets below are hexadecimal relative to the Mach-O `__TEXT` base
`0x100000000`. They locate the call instructions in the disassembly.

| Build | Image | Instructions | Clear | Read | SHA-256 |
|---|---|---:|---|---|---|
| Original | `guard4` | 36,790 | `1884c` | `1ae6c` | `955b1244d27dd2814f4f4a67cc998958bc5dee0b43552e1e78708f45b5b95ba3` |
| Original | `xcover` | 84,483 | `51ea4` | `52a40` | `b47eb95c21a2b6799d50bb9270cbf1c91a32514de003dfb4454568097209cdab` |
| Strict | `guard4` | 42,720 | `1c5ac` | `1eb94` | `9f99741ed35e6873d16521e4d30833440bc0fc590d647bd5f73308dfe331206b` |
| Strict | `xcover` | 97,966 | `5ef00` | `5fcc0` | `047febc6aec5894aedaf5033c53e56d7376167ec7de648a494b2be38d9053fa1` |
| Traps | `guard4` | 42,792 | `1c59c` | `1ec38` | `468cee62b6d668c6938e470672e9552b1c3b3c78985ad024eb7b165b90e489b9` |
| Traps | `xcover` | 97,797 | `5ec94` | `5fafc` | `fb33a8a5e6b65ba8f6e340f43d71ce2252355fd5a362c2633a5c082c488e7710` |

## Worker paths

The [build checker](verify/build.py) compares the addresses of selected
calls with those of the clear and read. We also followed branches from
each worker entry through its clear, loop and read. Each image has one
`feclearexcept` call site and one `fetestexcept` call site.
The clear uses mask `0x9f` and a failed clear rejects the run. On this host
invalid operation, division by zero, overflow and underflow have bits
`1`, `2`, `4` and `8`, respectively.

**[Four sites](verify/four/observer4.cpp).** The environment probes and
construction of the integer endpoints from 4 to 8 precede the clear.
Inside the loop the calls to `thin_lower`, `grad_all_faithful` and `l4_v_test`
are at `19320`, `1951c`, `1aa64` in the original and `1ced0`, `1d024`,
`1e22c` in the strict build. The value test reaches
[`acb_calc_integrate`](verify/four/l4_arb.cpp) at `130e0` or `16e34`
through `point_impl` and `l4_plackett_phi4_ex`. The strict build checks for
one FLINT thread at `16220` before the shared workspace is used.
When the stack empties the branch at `19284` or `1e9ec` leads to the read
with mask `0xf`. The worker records bit `8` separately. It rejects any
other bit in this mask or a scale warning before checking the stored
minimum and writing the trace.

**[Five sites](verify/five/xrun.hpp).** The warm-up results in the calling
thread are discarded. The `cmd_check` worker clears its own flags before
allocating the evaluation workspaces. It calls `values_of` at `52490` or
`5f6cc`, then dispatches the record type. We followed all 41 entries of the
switch table, including the shared determinant branch for P and S. The
indirect branch at `52704` or `5f9cc` jumps to `525f8` or `5f9d0`,
respectively, plus four times the byte indexed by the type minus ASCII
`0` in the table at `54a88` or `61c28`. The call to `uslabs` is at
`52940` or `5fc48`. The batch exhaustion tests lead to the read with mask
`7`. Fatal flags or a scale warning cause an exception that increments the
failure counter. The parent joins the worker and requires that counter to
be zero.

**Instructions and calls.** The strict builds use `fcmpe` comparisons.
Every `fcvt` widens a single to a double. The four single-precision
`frintp` and `fcvtzu` pairs in `xcover` round bucket counts for hash tables
in `tm4::mul_ref`. The double-precision `frintp` and the `fcvtas` are in
the unused search worker. We found no other calls that clear flags and no
direct writes to FPSR or FPCR in the executables.

The four-site path also uses FLINT, MPFR, GMP, system math routines and
the C++ runtime. The five-site path includes `ldexp`, `nextafter` and the
runtime. We inspected the linked FLINT 3.6.0, MPFR 4.2.2 and GMP 6.3.0
libraries for environment calls and register writes. The only matches
were `fegetround` and `fesetround` in FLINT's `fmpz_lll_is_reduced_d`
and `fmpz_lll_is_reduced_d_with_removal`. Starting from each `guard4`
image's FLINT imports, we followed direct calls and branches in the library
disassembly. Neither routine was reachable by those edges. This check does
not cover every indirect call or system library implementation.

### Checking the branches

The [path check](../audit/check_order.py) reconstructs the normal
control flow of each worker from its disassembly. At a conditional branch it
follows both successors. At the five-site switch it reads all 41 jump
offsets from the executable. At each instruction it tracks how many of
the required environment calls have been made in order. Revisiting the
same instruction in the same state adds no new paths.

On every path to a four-site trace write or a normal five-site worker
return, the clear and test must occur in order. The four-site check starts
again at each write. All the listed numerical calls and all floating-point
instructions in the loop must be reached only in the guarded state.
The check also follows the failure branches for a failed clear, fatal bits
and, where applicable, a bad trap setting. None reaches a write or a normal
return. These checks passed on all six images. Adding edges that skipped
the clear or the final test in the model gave 12 rejections in 12 trials.
The [short checks](../audit/README.md#short-checks) repeat eight of
these trials on the four images built from this package.

We treat an ordinary call as returning to the following instruction.
An explicit rejection on standard error, a throw, a trap or an abort
cannot establish success. This analysis does not inspect the internals
of callees or model exception unwinding. We checked the four-site
instructions outside the loop separately. They include the initial
environment probes, box initialization, the comparison of the stored
minimum with zero, output formatting and timing on the unwind path.
The five-site worker has no floating-point instructions outside the
guarded range.

## Repeating the inspection

Use a [fresh replay](README.md#check-the-proof) in the outer `data/`
directory. The quick mode builds both strict images. Run the path check
and save the disassembly for manual inspection.

```sh
python -IB ../audit/check_order.py runs/quick
inspection=$(mktemp -d runs/inspection.XXXXXX)
for image in runs/quick/bin/guard4 runs/quick/bin/xcover
do
    shasum -a 256 "$image"
    otool -L "$image"
    nm -u "$image"
    otool -tvV "$image" | c++filt > "$inspection/${image##*/}.asm"
done
```

Locate the calls in each listing and follow the loop branches above.
For a library named by `otool -L`, inspect its `nm -u` and `otool -tvV`
outputs for floating-point environment calls and accesses to FPSR and FPCR.

A small compiler experiment shows why the build uses the strict
floating-point model. The test function clears the flags, squares its
argument and returns zero if overflow or invalid operation is flagged.
With `-O3 -ffp-contract=off -fno-fast-math`,
the test preceded `fmul` and the function returned infinity at
`0x1p1023`. With
`-ffp-model=strict`, the multiply preceded the test and the function
returned zero. Both versions returned 2.25 at 1.5. The build checker
repeats the instruction order check on a [small function](verify/math/order.cpp)
of the same form with the actual compiler options.

We also exercised [the negative controls](verify/exception_control.hpp)
directly on the strict images. Each performs real arithmetic just after the
clear so its flag must survive the subsequent work. We used root 84
(77 visits including three Arb values) and unit `b23785` (26,911 records,
all eight active types and 2,406 determinant calls). Both builds passed
those cases without the controls.

| `D4_TEST_FENV` | Operation | `guard4` flags, exit 2 | `xcover` flags, exit 1 |
|---|---|---:|---:|
| `invalid` | zero divided by zero | 9 | 1 |
| `divzero` | one divided by zero | 10 | 2 |
| `overflow` | square of $2^{1023}$ | 12 | 4 |

Root 84 also raises the permitted underflow bit. For the five-site case all
26,911 records were counted before rejection. To repeat these controls, run
the following for each value. The two nonzero exits are expected.
The ordinary replay driver clears this variable and runs its own controls
on root 84 and the smaller [five-site fixture](data/five/controls/t03).

```sh
(
    set -e
    d=$(mktemp -d runs/flags.XXXXXX)
    dd if=data/five/tasks.txt of="$d/tasks.txt" bs=1 skip=523204 count=3630
    dd if=data/five/forest-00.zst bs=1 skip=3023993 count=94116 |
        zstd -dc > "$d/records.txt"
    export D4_TEST_FENV=invalid
    four=0
    five=0
    runs/quick/bin/guard4 "$d" 84 85 || four=$?
    runs/quick/bin/xcover check "$d/tasks.txt" "$d" 1 || five=$?
    test "$four" = 2
    test "$five" = 1
)
```

The byte ranges come from the [unit index](data/five/index.json).
These tests check flag retention on particular paths. The
[complete replay](REVIEW.md) checks the numerical decisions.

## Testing every root and unit

The [extended diagnostic](../audit/check_flags.py) uses the exact
binaries from a successful reference run. With `--all` it runs each
of the three controls on every root and unit. The [complete audit
instructions](../audit/README.md#complete-audits) save the log and
check the inventory against the two covers.

For a four-site root the only acceptable outcome is rejection at the
final flag test, with the intended bit and exactly the underflow bit
from the original index. Neither output file may contain a decision.
For a five-site unit the worker must report the intended bit, no
scale failure, every expected predicate count and every determinant
call. The error counter must contain only the increment for the single
worker's exception. A crash, a missing flag or an early exit fails
the diagnostic.

On December 14, 2026 UTC, the full diagnostic exited zero after
14,352.27 seconds with two workers. We checked the log against every
root and unit in the input index. All 12,288 four-site trials and
3,252 five-site trials rejected at the final flag test.

~~~text
PASS_FLAGS roots=4096 units=1084 rejections=15540
~~~

For each of the three errors, all 4,096 roots reported the expected
fatal bit and exactly the same 548 roots also reported underflow.
Every five-site unit reported the expected fatal bit after processing
its records. Together they accounted for 16,888,790 records and
1,616,988 determinant calls per error.

This checks the flags at the end of the actual traversals. It cannot
exclude a flag being cleared and raised again, or establish the
behaviour of a different build.

## Synchronous exceptions

The [trap replay](../audit/check_traps.py) checks the same cell covers
without relying solely on a flag surviving until the end of a traversal.
It builds temporary copies of the workers. Two inserted calls to
[the trap controls](../audit/fatal_traps.hpp) enable and check the traps.
See the [commands for both covers](../audit/README.md#complete-audits).
On the reference
M2 Pro the control register must read exactly `0x700` immediately after
setup and again before the ordinary flag test. This enables invalid
operation, division by zero and overflow while retaining nearest rounding,
gradual underflow and nontrapping inexact results.

| Image | Read original mode | Set mode | First readback | Last readback |
|---|---|---|---|---|
| `guard4` | `1c5fc` | `1c614` | `1c628` | `1ec18` |
| `xcover` | `5ecd8` | `5ecf0` | `5ed04` | `5fae0` |

The strict and trapping builds have the same ordered sequences of floating-point
operations in the disassembly, allowing for register allocation. Each
worker first runs three deliberate failures. On this machine each
operation raised a synchronous `SIGILL` with the expected syndrome
(`0xb2800001`, `0xb2800002` or `0xb2800004`). Only those controls
install a signal handler. In the numerical replay a fatal trap stops the
worker. A successful run still requires correct hardware, arithmetic and
library behaviour, including preservation of the control register during
the computation.

The complete run repeats the numerical traversals and all partition
readers.

On December 14, 2026 UTC, the complete trapping run finished with exit
zero in 5,299.00 seconds on two workers. It reported

```text
PASS_TRAP_CONTROLS workers=2 immediate=6
PASS_TRAPS decisions=12242616 underflow=548 units=1084 records=16888790
```

The unmodified witnesses passed both numerical covers with the traps
enabled. The 128 four-site receipts and 1,084 five-site receipts agreed
with the strict run on all counts and digests. These include the same
548 underflow roots and all 3,155,341,352 five-site traversal bytes.
Both independent partition readers passed for each cover.
