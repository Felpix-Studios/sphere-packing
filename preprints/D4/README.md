# The sphere packing problem in dimension 4

[Preprint (PDF)](sphere-packing-dimension-4.pdf) · [LaTeX source](latex/main.tex) · [Lean 4 proof](lean/README.md) · [Index by paper section](lean/docs/INDEX.md)

The greatest upper density of a packing of congruent balls in $\mathbb R^4$ is $\pi^2/16$. For unit balls, the greatest upper number of centers per unit volume is $1/8$. The lattice $\sqrt{2}D_4$ attains both maxima. The bounds hold for every packing. Among periodic packings, equality in either bound characterizes the lattice up to isometry. Deleting one center preserves both densities and gives a nonperiodic maximizer.

## Read the formal proof

| File | What to look for |
|---|---|
| [EndStatement.lean](lean/EndStatement.lean) | The four main claims and the definitions of a packing, both densities, periodicity and the lattice, using only Mathlib |
| [PaperStatements.lean](lean/PaperStatements.lean) | The three parts of Theorem 1.1, Proposition 2.1, the deleted-center example and disjoint open balls of any common positive radius |
| [SpherePacking.lean](lean/SpherePacking.lean) | The eleven public theorems and their axiom reports |
| [Proof guide](lean/docs/PROOF.md) | The mathematical argument and an example of an exact certificate |

## Check the proof

Use a POSIX shell, Python 3.11 or later, Git and elan. The toolchain and dependency lock pin Lean and Mathlib. An initial installation needs network access. Allow space for the libraries and about 12 GB of local build files. From this directory run

```sh
cd lean
scripts/check.sh
```

The driver compiles the 1,752 proof modules, audits the declarations, replays them through the kernel at trust level zero and checks the theorem types and dependencies. Require exit zero. Inspect `d4-kernel-build/verified.json` and `d4-cross/cross.json` beside `lean/`. The shorter command `scripts/check.sh sources` checks only the source inventory.

The default is one worker. A clean check with the [six-worker schedule](worker-map.json) and the locked libraries already installed took about six hours. Runtime and memory use vary by machine. The [verification guide](lean/docs/VERIFYING.md#worker-settings) explains how to use this schedule, resume a build and interpret the results.

All proof-specific inputs are here, including four coefficient files and 26 matrix files. Lean checks the identities and inequalities it uses. The proof requires no external solver or previous run and uses no `native_decide`. The public theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Method

Let $\Lambda$ be a packing of unit balls. For $p\in\Lambda$ let $B_\Lambda(p)$ be the sum of $((\sqrt{8}-|p-q|)_+/(\sqrt{8}-2))^3$ over $q\in\Lambda$ distinct from $p$. For every finite $X\subseteq\Lambda$ the proof gives

$$
\mathrm{vol}_4\left(\bigcup_{p\in X} B_{\sqrt{2}}(p)\right)
\ge 8|X|+\frac16\sum_{p\in X}(24-B_\Lambda(p))
\ge 8|X|.
$$

The count uses neighbors in the whole packing. If the count is at least 24, a radial rescaling reduces it to exactly 24. The weight of the sites outside the nearest 24 then equals the weight missing from 24 contacts. One marked inequality bounds that missing weight on two successive intervals. The [two-case argument](lean/docs/PROOF.md#the-count-and-its-equality-case) tests either one large contribution or the combined effect of the smaller ones. This puts the nearest 24 directions in the range of a rigidity estimate, which forces a regular 24-cell of contacts. A count above 24 is impossible since the rescaling would have moved every neighbor strictly beyond contact.

For the volume estimate, a sector partition reduces the problem to scores of cells with at most five sites. The four-site and five-site cases use one angular comparison on nested faces. Summing the scores yields the first inequality. Applying the estimate in balls of increasing radius gives the density bound uniformly over the observation center.

## Build the paper

From the `latex/` directory run `latexmk -pdf -outdir=build main.tex` with a TeX installation that includes AMS-LaTeX and BibTeX. The [PDF](sphere-packing-dimension-4.pdf) is included for reading without a TeX installation.

## Acknowledgments

AI assistants helped develop the argument and formalization, write the manuscript and review the proof. The proof has not had external peer review. The author was made aware of a solution produced by an internal version of Claude at Anthropic several months ago.
