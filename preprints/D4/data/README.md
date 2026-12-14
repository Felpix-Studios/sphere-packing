# Computer-assisted checks for the D4 preprint

[Preprint (PDF)](../sphere-packing-dimension-4.pdf) · [Local certificates](LOCAL.md) · [Data formats](STORAGE.md) · [Verification record](REVIEW.md) · [Exception audit](EXCEPTIONS.md)

Run the commands on this page from the outer `data/` directory. From the repository root, enter it once.

```sh
cd preprints/D4/data
```

The inner `data/` directory holds the witnesses. Its name preserves the paths in the reviewed [manifest](SHA256SUMS).

## Contents

| Path | Purpose |
|---|---|
| [data/star](data/star), [archive index](data/archive.json) | Local polynomial witnesses, Gram and slack data, the angular identity and the matching certificates |
| [data/four](data/four) | Six-coordinate grid, word of decisions and per-root index |
| [data/five](data/five) | Ten-coordinate grid, task prefixes, compressed proof records, walk digests and test cases |
| [verify/check.py](verify/check.py) | Run controller, fresh output, stop and resource checks |
| [verify/star](verify/star), [verify/math](verify/math) | Local proofs, exact identities, probes and controls |
| [verify/four](verify/four), [verify/five](verify/five) | C++ numerical tests and independent readers for both partitions |
| [SHA256SUMS](SHA256SUMS) | SHA-256 for every file in `data/` and `verify/` |
| [../audit](../audit/README.md) | Supplementary audits and their [separate checksums](../audit/SHA256SUMS) |

## Requirements

The reference run uses an Apple M2 Pro, macOS 27.0.1 and Apple Clang 21.0.0 (clang-2100.3.34.2). Use the native arm64 toolchain. The guarded builds require `-ffp-model=strict` and disable contraction. The full check uses macOS `otool` and `nm` and compares two rebuilt executables with the strict reference images. A different processor, SDK or compiler can change these images. See [the build checks](verify/build.py) and [the exception audit](EXCEPTIONS.md).

- CPython 3.14 with `compression.zstd`, plus [the Python dependencies](requirements.txt). The reference interpreter was 3.14.6.
- C++20, Apple Command Line Tools, SQLite and zlib. The drivers call `/usr/bin/clang++`.
- `pkg-config`, FLINT 3.6.0 with Arb, MPFR 4.2.2, GMP 6.3.0 with C++ bindings, yyjson 0.12.0 and zstd 1.5.7. Install the headers and libraries as well as the Python bindings.
- Allow 4 GiB of free disk space after installation. Each run has a 1 GiB output budget and a 2 GiB resident memory guard. The monitor reserves at least 2 GiB of free space.

With the command line tools and Homebrew installed, prepare the environment as follows. Check the versions before comparing a build with the reference.

```sh
brew install python@3.14 pkgconf flint mpfr gmp yyjson zstd
pkg-config --modversion flint mpfr gmp yyjson libzstd
/usr/bin/clang++ --version
python3.14 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -c 'import flint, psutil, compression.zstd'
```

## Check the proof

**Strict reference replay.** On December 14, 2026 UTC, all eight groups passed in 1 hour 3 minutes 5 seconds with four workers on the reference M2 Pro. Both complete covers matched the December 13 run. The 548 four-site roots with underflow were also the same. The [verification record](REVIEW.md#standalone-replay) gives the two success lines and the comparison.

Each invocation needs a **new** output directory. The programs build their own executables and unpack inputs in that directory. They check the input manifest at the start and again at the end. Use the following for a short installation test and a complete run.

```sh
python -B verify/check.py --mode quick --out runs/quick
nice -n 10 python -B verify/check.py --jobs 4 --out runs/full
```

The full run must exit zero and print `PASS_D4_FULL groups=8` followed by the digest of `SHA256SUMS`. Check that `runs/full/status.json` says `passed` and `child_exit` is zero. Compare the [reference totals](REVIEW.md#reference-totals).

The [supplementary audits](../audit/README.md) run separately. They check the printed price bounds, the determinant masks and the worker branches. They also repeat the deliberate errors and hardware-trap calculations reported in §12. Use the [short checks](../audit/README.md#short-checks) after `quick` or the [complete audits](../audit/README.md#complete-audits) after `full`.

| Mode | Work |
|---|---|
| `data` | Verify the input manifest and unpack all indexed tables and five-site record frames. No compiler needed. |
| `quick` | Build and scan, check simple local signs and arithmetic, read the four-site word, reconstruct the five-site grid, run corruption tests and repeat one numerical unit of each cover. |
| `stars` | Repeat all four local groups, including the lower cells, angular archive, pairing, harmonic signs and two expansions of the marked and dispersion witnesses. |
| `cells` | Repeat the arithmetic checks, both complete numerical covers and all partition readers. |
| `full` | Default. Run all eight groups together. |

The first two modes are diagnostics. For a diagnostic on a different Apple Silicon build, `--allow-different-build` permits the calculation to continue if the instruction checks pass. A changed image produces `DIFFERENT_BUILD_D4_` and requires its own arithmetic assessment. It cannot produce the reference success line.

The option `--jobs` accepts 1 through 6 and defaults to 1. It controls simultaneous cell workers. Each four-site worker requires FLINT to report one thread before quadrature. Progress and failures go to `run.log` under the chosen output directory. The four local transcripts `geometry.txt`, `kissing.txt`, `low.txt` and `joint.txt` record their detailed commands as each group finishes. For example, in another terminal use

```sh
tail -f runs/full/run.log
cat runs/full/status.json
```

To stop, create `runs/full/STOP`. An interrupted run is incomplete. Keep it for diagnosis and start a new run in a fresh directory. The driver writes individual receipts as units finish and `result.json` after the last input and executable checks.

## What the computation establishes

The angular checks use exact algebra and 224-bit Arb enclosures. The four-site centre calculation uses Arb at 64-bit working precision with a 40-bit accuracy goal and requires strict positivity after paying for variation. Four-site derivatives, thin-pyramid bounds and five-site numerical decisions use guarded binary64 enclosures. The proof assumes faithful compilation, nearest rounding with ties to even, gradual underflow, separate operations without reassociation or fusion, and the stated FLINT integration contract.

The strict replay requires arithmetic to execute between the worker's clear and read of exception flags and intervening calls to preserve those flags. The workers rejected [all 15,540 deliberate errors](REVIEW.md#deliberate-errors-on-every-input) after traversal. Both cell covers also passed a [second replay with hardware traps](REVIEW.md#repeating-the-covers-with-hardware-traps). That check requires the traps to stay enabled and interrupt any fatal operation immediately.

The independent partition readers check coverage, including shared endpoints and retained faces. The numerical checkers establish the implications of the recorded tests. Some derivative tests exclude a negative global minimum without proving a pointwise sign on a box. The proof explains why these implications suffice. Hashes, sample calculations and logs cannot replace the checks.

## Names in the source comments

Comments in `verify/` name working notes and earlier Python modules from the development, for example `PROOF-pslab.md`, `NOTES-fast.md` and `tmjet4.py`. Those files are not in this folder. Some optional search helpers also import modules that are absent. The checks do not use them.

The paper gives the arguments for the tests that the comments describe. Polynomial models and their remainders are in §§10.2 to 10.4, the determinant coordinate is in §10.6, derivatives are in §10.7, thin pyramids are in §§9.6 and 10.8, and the exclusion of boxes by leading minors is in §§5.7 and 11.4. `PROOF-double-tier.md` concerns a double-precision mode of the Bernstein code. The check turns that mode off and requires that it closed no box. A comment in `c5u.cpp` asks for a separate review of the determinant test. The [verification record](REVIEW.md#what-was-reviewed) lists that internal review.

## Sources

The angular check reconstructs the rational identities of David de Laat, Nando M. Leijenhorst and Willem H. H. de Muinck Keizer, [Optimality and uniqueness of the D4 root system](https://arxiv.org/abs/2404.18794v2), using their [verification data](https://data.4tu.nl/datasets/74ce1c25-6fca-4680-8a36-e9c18e7e9594). The tangent estimate uses the integer weights of Tejasvi Singh Tomar, [The 24-cell conjecture in the all-contact case and near D4](https://hexagonmath.org/2611.00390v2), with [supplementary certificates](https://zenodo.org/records/23720965). The [paper](../sphere-packing-dimension-4.pdf) gives the mathematical references and the scope of each use.

See [third-party material](THIRD-PARTY.md) for the data attribution and license notice.
