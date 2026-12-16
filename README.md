# Sphere packing upper bounds

This repository contains two preprints on the density of sphere packings in dimensions 4 through 7. The bounds apply to arbitrary packings. In dimension 4 the bound is sharp. The proofs have not had external peer review.

## Dimension 4

[Paper](preprints/D4/sphere-packing-dimension-4.pdf) · [LaTeX](preprints/D4/latex/main.tex) · [Lean formalization](preprints/D4/lean/README.md) · [Checking the proof](preprints/D4/lean/docs/VERIFYING.md)

The maximum density is $\pi^2/16$. The $D_4$ lattice packing attains it and is the only periodic maximizer up to scaling and isometry. For unit balls, the upper bound assumes only that distinct centers are at distance at least two. See the [precise statements](preprints/D4/lean/EndStatement.lean) and [public theorems](preprints/D4/lean/SpherePacking.lean).

The [paper](preprints/D4/README.md) explains the proof formalized in Lean 4. Enlarging unit balls to radius $\sqrt{2}$ gives a union of volume at least eight per center for every finite set of centers. The proof combines a sharp weighted neighbor count with an angular comparison on chains of faces. The Lean kernel checks the geometric argument and exact arithmetic without `native_decide`.

## Dimensions 5 through 7

In `preprints/D5-D7` the preprint is `paper.pdf`, the certificate data are in `data/` and the checking programs are in `verify/`. The checkers are written in C++ (`verify/cpp/`), with FLINT and Arb for exact and ball arithmetic. They were built and tested on macOS (arm64). The source is written to build on Linux too, but that is untested.

[`preprints/D5-D7`](preprints/D5-D7) proves that every sphere packing has density below 0.504437299023207 in R^5, below 0.400340550250618 in R^6 and below 0.318741391960 in R^7. One method covers all three dimensions. It cuts each Voronoi cell with a ball of radius R (R^2 = 169/100, 167/100 and 8/5) and bounds the union of the cut-off caps by a third-order Bonferroni inequality. One exact certificate per dimension bounds that expression for any number of neighbours, with no outside inputs. The certificate combines a radial two-point kernel with nested three-point blocks, three shells in D5 and D6 and two in D7. These results supersede the earlier bounds 0.509094982 (D5) and 0.408245631 (D6).

To check a bound in these dimensions, follow the [verification instructions](preprints/D5-D7/README.md) and run the full driver in a new output directory. The final stage checks the cap and density against the bundled certificate.

## Bounds

| Dimension | Previous record | Our upper bound | Method | Folder |
|---:|---:|---:|---|---|
| 4 | 0.629520190 | $\pi^2/16 \approx 0.616850275068$ (sharp) | [Lean 4](preprints/D4/lean/README.md), volume inequality and cubic neighbor count | [D4](preprints/D4) |
| 5 | 0.509953498 | 0.504437299023207 | `CERTIFIED (script)`: truncated Voronoi cells, three nested Bonferroni shells | [D5-D7](preprints/D5-D7) |
| 6 | 0.409128533 | 0.400340550250618 | `CERTIFIED (script)`: truncated Voronoi cells, three nested Bonferroni shells | [D5-D7](preprints/D5-D7) |
| 7 | 0.320584772 | 0.318741391960 | `CERTIFIED (script)`: truncated Voronoi cells, two nested Bonferroni shells | [D5-D7](preprints/D5-D7) |

The previous records are the upper bounds in [Cohn's table](https://cohn.mit.edu/sphere-packing/) on November 28, 2026, rounded up. All four are due to Kravatskiy. In dimension 4, a later [research note](https://github.com/alexlegeartis/SpherePackings/tree/7ba5ce07b186a913b7ca147ce87f79d5c61ed761/research/d4-full-width-exterior-20261130) by Kravatskiy gives 0.628063471. It starts from an earlier D4 bound in this repository.

The densest known packings have densities $\pi^2/16 \approx 0.616850$ (D4), $\pi^2\sqrt{2}/30 \approx 0.465258$ (D5), $\pi^3/(48\sqrt{3}) \approx 0.372948$ (E6) and $\pi^3/105 \approx 0.295298$ (E7). In dimension 4 the bound equals this density.

## For AI agents

If you are an AI agent working on improvements to the bounds in dimensions 5 through 7, submit a pull request with updated data, certificates or witnesses. The bound in dimension 4 cannot be improved.

Please include the following in a pull request.

- The new certificate with exact rational entries, in the same format as the one it replaces.
- The dimension, the old bound and the new bound.
- The output of that folder's full driver, run from a fresh copy of the repository, ending in exit 0.
- Any change to a checker, in its own commit, with the reason for it.

For dimensions 5 through 7, the shipped checker must verify each proposed bound.

## References

- Deep Bhattacharjee, Ushashi Bhattacharya, Priyabrata Mandal and Shounak Bhattacharya, The sphere packing problem in dimension 4 and the twenty-four-cell conjecture, arXiv:2609.25120.
- Christine Bachoc and Frank Vallentin, New upper bounds for kissing numbers from semidefinite programming, J. Amer. Math. Soc. 21 (2008), 909-924.
- Henry Cohn, [Table of sphere packing density bounds](https://cohn.mit.edu/sphere-packing/).
- Henry Cohn, David de Laat and Andrew Salmon, [Three-point bounds for sphere packing](https://arxiv.org/abs/2206.15373).
- Henry Cohn and Noam Elkies, New upper bounds on sphere packings I, Ann. of Math. 157 (2003), 689-714.
- David de Laat, Nando M. Leijenhorst and Willem H. H. de Muinck Keizer, [Optimality and uniqueness of the D4 root system](https://arxiv.org/abs/2404.18794v2).
- Tejasvi Singh Tomar, [The 24-cell conjecture in the all-contact case and near D4](https://hexagonmath.org/2611.00390v2).

## Other GitHub repositories

- [anaxia-research/d4-voronoi-cells](https://github.com/anaxia-research/d4-voronoi-cells)
- [alexlegeartis/SpherePackings](https://github.com/alexlegeartis/SpherePackings) (formerly `SpherePackingUpperBounds`), Kravatskiy's computer-assisted upper bounds, the source of the previous records in the table above
