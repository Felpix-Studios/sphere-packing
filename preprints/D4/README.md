# The sphere packing problem in dimension 4

[Preprint (PDF)](sphere-packing-dimension-4.pdf) · [LaTeX source](latex/main.tex) · [Computer-assisted checks](data/README.md) · [Supplementary audits](audit/README.md)

Lean Formalization in Progress

This preprint gives a computer-assisted proof of the sharp bound
$\Delta_4=\pi^2/16$ for packings of congruent balls in $\mathbb R^4$. With unit balls the greatest upper number of centres per unit volume is $1/8$. The lattice $\sqrt{2}D_4$ attains both bounds and is the only periodic maximizer up to isometry. Deleting one ball preserves upper density, so uniqueness cannot hold for all packings.

The [paper](sphere-packing-dimension-4.pdf) gives the written argument and the numerical enclosure proofs. The [witness checker](data/README.md#check-the-proof) uses the arithmetic and execution assumptions in the [verification record](data/REVIEW.md). AI assistants helped develop the argument and the programs, write the paper and review the proof. The proof has not had external peer review.

The author was made aware of a solution produced by an internal version of Claude at Anthropic several months ago.

## Method

Let $\Lambda$ be a packing of unit balls, put $a=\sqrt{2}$ and let $B(p)$ sum the weights $((2a-|p-q|)_+/(2a-2))^3$ over $q\ne p$ in $\Lambda$. For every finite $X\subseteq\Lambda$ we obtain

$$
\operatorname{vol}_4\left(\bigcup_{p\in X} B_a(p)\right)
\ \ge\ 8\,\#X+\frac16\sum_{p\in X}(24-B(p))
\ \ge\ 8\,\#X.
$$

Two local arguments give this result.

1. **The count.** Normalize a putative star of weight at least 24 to weight exactly 24. A dispersion inequality and two marked angular inequalities concentrate the mass on 24 directions. Harmonic bounds and a pairing argument then force the regular 24-cell.
2. **The volume.** Partition the open neighbourhood of a finite packing into sectors indexed by at most five sites. A common factor relates each sector's volume and angle fractions to those of its full cell. Summing the cell inequalities counts each site once and each unordered edge at most once. The two largest cell types require finite covers of squared edge lengths.

In every ball of radius $t>0$ the covered fraction is at most $(\pi^2/16)(1+(1+\sqrt{2})/t)^4$, uniformly in the centre of the ball. Any positive local deficit recurs with positive frequency in a periodic packing. At equality the regular contact shells propagate to a single lattice.

## Contents

| Path | Purpose |
|---|---|
| [sphere-packing-dimension-4.pdf](sphere-packing-dimension-4.pdf) | Written proof, including the signs, boundary cases, numerical methods and verification criteria |
| [latex](latex) | LaTeX source of the paper. From that folder, `latexmk -pdf -outdir=build main.tex` writes `build/main.pdf`. |
| [data](data/README.md) | Witnesses, numerical checks, dependencies, instructions and review record for the written proof |
| [audit](audit/README.md) | Independent price checks, interval-mask tests, worker control flow, deliberate errors and hardware traps |

A clone includes the mathematical inputs for the proof. The check needs no solver or previous run. Some modules retain optional search helpers. Their original discovery runs and solver inputs are outside this distribution.
