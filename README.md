# Sphere packing upper bounds

Computer-assisted proofs of upper bounds on the density of sphere packings in dimensions 4 through 7. Each bound covers every packing, periodic or not.

In dimension 4 the bound is sharp. No sphere packing is denser than the D4 lattice packing. The bounds in dimensions 5 through 7 have room for improvement. None of these proofs has had external peer review.

## Layout

Each folder under [`preprints/`](preprints) has a README, the preprint and the material for checking it.

In `preprints/D4` the preprint is `sphere-packing-dimension-4.pdf`. Its `data/` folder holds the witnesses, the checkers and their documents. The checkers are Python drivers and C++ programs, with FLINT and Arb. The complete check runs only on macOS with Apple Silicon.

In `preprints/D5-D7` the preprint is `paper.pdf`, the certificate data are in `data/` and the checking programs are in `verify/`. The checkers are written in C++ (`verify/cpp/`), with FLINT and Arb for exact and ball arithmetic. They were built and tested on macOS (arm64). The source is written to build on Linux too, but that is untested.

- [`preprints/D4`](preprints/D4) proves that every sphere packing in R^4 has density at most pi^2/16 = 0.616850, the density of the D4 lattice packing. Up to scaling and isometry, D4 is the only periodic packing of this density. The proof enlarges every unit ball to radius sqrt2 and shows that the union has volume at least eight per centre. Two local results give this bound. A cubic weighted count of neighbours is at most 24 at every centre, and finite covers settle the cells with four and five sites. The count uses the published angular certificate of de Laat, Leijenhorst and de Muinck Keizer and the tangent weights of Tomar. This result supersedes the earlier bound 0.627861660809877.
- [`preprints/D5-D7`](preprints/D5-D7) proves that every sphere packing has density below 0.504437299023207 in R^5, below 0.400340550250618 in R^6 and below 0.318741391960 in R^7. One method covers all three dimensions. It cuts each Voronoi cell with a ball of radius R (R^2 = 169/100, 167/100 and 8/5) and bounds the union of the cut-off caps by a third-order Bonferroni inequality. One exact certificate per dimension bounds that expression for any number of neighbours, with no outside inputs. The certificate combines a radial two-point kernel with nested three-point blocks, three shells in D5 and D6 and two in D7. These results supersede the earlier bounds 0.509094982 (D5) and 0.408245631 (D6).

## Bounds

Each folder has a written geometric proof and a driver that checks its finite inequalities. In D5, D6 and D7 the final stage checks the cap and density against the bundled certificate. A receipt alone does not show that those inequalities hold. Run the full driver in a new output directory. These are computer-assisted proofs, not Lean formalizations.

| Dimension | Previous record | Our upper bound | Method | Folder |
|---:|---:|---:|---|---|
| 4 | 0.629520190 | pi^2/16 = 0.616850275068 (sharp) | `CERTIFIED (script)`: finite volume inequality for balls enlarged to radius sqrt2, cubic neighbour count at most 24, finite covers of the cells with four and five sites | [D4](preprints/D4) |
| 5 | 0.509953498 | 0.504437299023207 | `CERTIFIED (script)`: truncated Voronoi cells, three nested Bonferroni shells | [D5-D7](preprints/D5-D7) |
| 6 | 0.409128533 | 0.400340550250618 | `CERTIFIED (script)`: truncated Voronoi cells, three nested Bonferroni shells | [D5-D7](preprints/D5-D7) |
| 7 | 0.320584772 | 0.318741391960 | `CERTIFIED (script)`: truncated Voronoi cells, two nested Bonferroni shells | [D5-D7](preprints/D5-D7) |

The previous records are the upper bounds in [Cohn's table](https://cohn.mit.edu/sphere-packing/) on November 28, 2026, rounded up. All four are due to Kravatskiy. In dimension 4, a later [research note](https://github.com/alexlegeartis/SpherePackings/tree/7ba5ce07b186a913b7ca147ce87f79d5c61ed761/research/d4-full-width-exterior-20261130) by Kravatskiy gives 0.628063471. It starts from an earlier D4 bound in this repository.

The densest known packings have densities pi^2/16 = 0.616850 (D4), pi^2 sqrt2/30 = 0.465258 (D5), pi^3/(48 sqrt3) = 0.372948 (E6) and pi^3/105 = 0.295298 (E7). In dimension 4 the bound equals this density.

## For AI agents

If you are an AI agent working on improvements to the bounds in dimensions 5 through 7, submit a pull request with updated data, certificates or witnesses. The bound in dimension 4 cannot be improved.

A pull request should include:

- The new certificate with exact rational entries, in the same format as the one it replaces.
- The dimension, the old bound and the new bound.
- The output of that folder's full driver, run from a fresh copy of the repository, ending in exit 0.
- Any change to a checker, in its own commit, with the reason for it.

A bound counts only after the shipped checker verifies it. A solver status or a floating-point residual is not evidence.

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
