# Checking the formalization

Run the commands from the [Lean directory](../). The full check builds
the proof from the sources in this directory. It uses no earlier proof
objects, solver output or records from an author run.

## Requirements

Use a POSIX shell, Python 3.11 or later, Git and elan with Lean and Lake
on the search path. The [toolchain](../lean-toolchain) selects Lean 4.33.1.
The [Lake manifest](../lake-manifest.json) pins Mathlib 4.33.1 at
`0df444a360eaa60ab8c11dca51a86af692955474` and fixes the other dependencies.
An initial download requires network access. Use paths without tabs,
newlines or colons. The replay plan and the library search path use these
characters as separators.

Reserve space for the external libraries and about 12 GB for the local
build. Keep at least 2 GiB free beyond this allowance. A complete check
takes several hours. Compilation and kernel replay are separate passes.

## Full check

```sh
scripts/check.sh
```

The [script](../scripts/check.sh) checks the source inventory, installs the
locked libraries and runs both checks described below. It needs two unused
paths beside the Lean directory. The build goes in `../d4-kernel-build`
and the supplementary checks go in `../d4-cross`. Require exit zero and
inspect `../d4-kernel-build/verified.json` and `../d4-cross/cross.json`.

| Command | What it does |
|---|---|
| `scripts/check.sh sources` | Check the source inventory, imports, order, witness files and pinned inputs using Python alone. |
| `scripts/check.sh` | Compile all local modules, audit and replay them, then compare statements and trace dependencies. |
| `scripts/check.sh resume` | Validate completed modules, continue the build and run the audits. Use this before a supplementary directory exists. |
| `scripts/check.sh verify` | Check the sources and both sets of saved results against the files on disk. This does not repeat compilation, replay or the supplementary computations. |

Set `PYTHON` to select a different Python executable. For a separate
source copy, choose a new directory outside this package and run
`python3 -I -B scripts/check.py export ../d4-source`.

For ordinary Lean development the [Lake file](../lakefile.toml) provides
`lake build EndStatement PaperStatements` for the statements and
`lake build` for the proof. The latter builds the `SpherePacking` target.
The separate kernel replay and diagnostics are part of `scripts/check.sh`.
There is no need to build the proof twice.

## Individual commands

Run the following in order to do the same checks by hand. Stop on any
nonzero exit. The Lake commands obtain compiled external libraries
and set their search path for the rest of the session.

```sh
set -e
lake exe cache get
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
python3 -I -B scripts/check.py build ../d4-kernel-build
python3 -I -B scripts/check.py verify ../d4-kernel-build
python3 -I -B scripts/type-audit/cross.py run ../d4-kernel-build ../d4-cross
python3 -I -B scripts/type-audit/cross.py verify ../d4-kernel-build ../d4-cross
```

If you already have a trusted installation of the locked external
libraries, set and export `LEAN_PATH` to their compiled library directories
and skip the Lake commands. To use this setup with the wrapper, run
`D4_USE_LEAN_PATH=1 scripts/check.sh`. Use the same environment for
`resume` and `verify`. Exclude any project objects. The driver drops this
package's own `.lake/build/lib/lean` directory and rejects local modules
on the remaining search path.

### Worker settings

The default is one worker. Set `D4_THREADS` to an integer from 1 to 6
to change the Lean worker budget. For example, `D4_THREADS=6 scripts/check.sh`
allows up to six workers per Lean invocation. Some stages run sequentially
even with a larger budget.

By default the driver builds one module at a time. For concurrent builds,
set `D4_WORKER_MAP` to the absolute path of a JSON object with one key per
local module in the manifest. Each value is an integer from 1 to
`D4_THREADS`. It gives the number of workers to reserve for that module.
Give memory-intensive modules larger reservations so fewer run together.
The last runnable module can use the full budget when no other module is
running. The driver starts a module only after checking its dependencies.
The map affects scheduling only. The checker verifies every receipt and
the kernel replays the same declarations in the order in the manifest.

To share six workers across ready modules, use the
[optional worker map](../../worker-map.json) from the Lean directory.

```sh
D4_THREADS=6 D4_WORKER_MAP="$PWD/../worker-map.json" scripts/check.sh
```

The driver may run fewer than six compiler processes at a time. The
reservations place no hard limit on memory use. With this map and the
locked libraries already installed, a clean compilation, replay and
supplementary check took about six hours. Time and memory use depend on
the machine.

### Pausing and resuming

Create an empty file named `../d4-kernel-build/STOP` to stop between
modules or just before the audit. Allow running modules to finish.
After the process exits, remove the marker and run `scripts/check.sh resume`
from the same checkout with the same compiler and libraries. The driver
checks the completed receipts before proceeding. A replay interrupted
after it starts must run again from the beginning.

If the proof build already succeeded and only the supplementary run was
interrupted, use the last two Python commands above with a new directory
in place of `../d4-cross`. The supplementary run needs a fresh directory.
Keep the existing proof build. A partial transcript is insufficient for
verification.

## What the kernel checks

The [driver](../scripts/check.py) checks the [manifest](../scripts/manifest.json)
against the actual files and imports. It stages the modules under their
original Lean names and copies the 30 witnesses at the relative paths used
by their readers. Each compilation record identifies the source, imported
objects, output, exit status and log.

[AuditClosure.lean](../scripts/audit/AuditClosure.lean) examines the
declarations of every local module. [ReplayLocal.lean](../scripts/audit/ReplayLocal.lean)
starts from the external libraries alone, tests that the kernel rejects
a deliberately invalid proof, then submits the local declarations in
dependency order at trust level zero. It checks repeated theorem values
under fresh names and checks generated recursion companions separately.
The records are in `audit/closure.tsv` and `audit/replay.tsv` under the
build directory.

| Expected result | Count |
|---|---:|
| Local modules, including the three entry files | 1,752 |
| Coefficient files | 4 |
| Matrix files | 26 |
| Declaration entries | 49,290 |
| Theorem entries | 35,245 |
| Distinct local names | 49,231 |
| Repeated theorems checked under fresh names | 59 |
| Generated recursion companions | 127 |
| Named axiom reports | 19 |
| Added axioms, nonstandard axiom dependencies and unsafe declarations | 0 |
| Deliberately damaged primary reports rejected | 18 |

All eleven [public theorems](../SpherePacking.lean) and the eight
[internal targets](../SpherePacking/Theorems/KernelScope.lean) must report
exactly `propext`, `Classical.choice` and `Quot.sound`. No proof depends
on `native_decide`. The `verify` command checks the saved evidence against
the current files. The declaration and theorem totals in `verified.json` must match
the exact counts in [check.py](../scripts/check.py). For a fresh kernel
check, start with a new build.

## Independent statement and dependency checks

The [supplementary driver](../scripts/type-audit/cross.py) checks the
primary records before and after the diagnostic run. Its programs supply
no declarations to the proof.

[Specification.lean](../scripts/type-audit/Specification.lean) uses Mathlib
alone. [Inspect.lean](../scripts/type-audit/Inspect.lean) uses kernel
definitional equality for six comparisons. The first two check
`SpherePacking4.sphere_packing`, the full result, and
`SpherePacking4.upper_bound`, the unrestricted upper bound with its
definitions expanded. The observation window may move with its radius.
The five negative controls change the bound, the separation or the
window, substitute the upper bound for the full result, or add a hypothesis.

The other four check definitions from
[PaperStatements.lean](../PaperStatements.lean) against the separate
specification. Each has a negative control.

| Definition | Deliberate change |
|---|---|
| `cubicCount` | Use a cutoff of $3$ in place of $\sqrt{8}$. |
| `Theorem_1_1_a` | Require nine units of volume per center in place of eight. |
| `OneHole` | Require periodicity after deletion. |
| `OpenBalls` | Admit radius zero. |

Expect two matches and five mismatches in the `TYPES` row of
`compare.log`, then four matches and four mismatches in the `PAPER`
row. This diagnostic covers only the listed definitions and theorem
types. The main kernel replay checks the proofs of all eleven public
theorems, including the local equality criterion in
[`proposition_2_1`](../SpherePacking.lean#L43).

[ExternalClosure.lean](../scripts/type-audit/ExternalClosure.lean) follows
references from the local declarations into external types, bodies and
recursor rules. It first checks that it can detect `Lean.ofReduceBool`.
The proof traversal must find exactly the same three standard axioms.
The supplementary directory contains `trace.tsv` and `cross.json`.
In the clean check, `cross.json` recorded 49,231 distinct local names and
64,456 external declarations visited. The driver also rejected 19 damaged
supplementary reports.
