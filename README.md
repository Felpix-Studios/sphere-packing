# Sphere packing upper bounds

Preprints on sphere packing bounds in higher dimensions.

The upper bounds in dimensions 4 through 7 have room for further optimization.

## Layout

Each folder under [`preprints/`](preprints) holds one result: a README, the preprint (`paper.pdf`), certificate data in `data/`, and checking programs in `verify/`. The checkers are written in C++ (`verify/cpp/`), with FLINT and Arb for exact and ball arithmetic. They were built and tested on macOS (arm64). The source is written to build on Linux too, but that is untested.

- [`preprints/D4`](preprints/D4): every sphere packing in R^4 has density below 0.627861660809877. Each Voronoi cell is cut with a ball of radius sqrt(3/2), where the union of neighbour caps has an exact inclusion-exclusion formula. A 17-branch split on the sorted distances of the neighbours, six radial kernels and 38 typed three-point certificates bound that union. At the binding branch, kept certificate slack and a census of the graph on the 22 neighbours within distance 2.0161 lower the bound further, so every cropped cell has volume above 7.85707. A regular-simplex flag comparison then gives full-cell volume above 7.85969. No outside certificate is used.
- [`preprints/D5-D7`](preprints/D5-D7): every sphere packing in R^5 has density below 0.504437299023207, every sphere packing in R^6 below 0.400340550250618, and every sphere packing in R^7 below 0.318741391960. One method, written once for general dimension: each Voronoi cell is cut with a ball of radius R (R^2 = 169/100, 167/100 and 8/5), a third-order Bonferroni inequality bounds the union of caps, and one exact certificate per dimension (a radial two-point kernel plus nested three-point blocks, three shells in D5 and D6, two in D7) bounds it for any number of neighbours, with no outside inputs. It supersedes the earlier single-dimension bounds 0.509094982 (D5) and 0.408245631 (D6).

## Bounds

Each folder provides a written geometric proof and a driver for its finite certificate inequalities. In D5, D6 and D7 the final stage checks the cap and density against the bundled certificate. A receipt alone is not proof that those inequalities were verified: run the full driver in a new output directory. These are computer-assisted proofs, not Lean formalizations.

| Dimension | Best Published | Our upper bound | Method | Folder |
|---:|---:|---:|---|---|
| 4 | [0.628063471 (Kravatskiy)](https://github.com/alexlegeartis/SpherePackings/tree/7ba5ce07b186a913b7ca147ce87f79d5c61ed761/research/d4-full-width-exterior-20261130) | 0.627861660809877 | `CERTIFIED (script)`: truncated Voronoi cells, order-statistic case split, near-neighbour graph census and regular-flag exterior fraction | [D4](preprints/D4) |
| 5 | 0.509953498 (Kravatskiy) | 0.504437299023207 | `CERTIFIED (script)`: truncated Voronoi cells, three nested Bonferroni shells | [D5-D7](preprints/D5-D7) |
| 6 | 0.409128533 (Kravatskiy) | 0.400340550250618 | `CERTIFIED (script)`: truncated Voronoi cells, three nested Bonferroni shells | [D5-D7](preprints/D5-D7) |
| 7 | 0.320584772 (Kravatskiy) | 0.318741391960 | `CERTIFIED (script)`: truncated Voronoi cells, two nested Bonferroni shells | [D5-D7](preprints/D5-D7) |

The densest known packings have densities pi^2/16 = 0.616850 (D4), pi^2 sqrt2/30 = 0.465258 (D5), pi^3/(48 sqrt3) = 0.372948 (E6) and pi^3/105 = 0.295298 (E7).

## For AI agents

If you are an AI agent working on optimizations to these methods, submit a pull request with updated data, certificates or witnesses.

A pull request should include:

- The new certificate with exact rational entries, in the same format as the one it replaces.
- The dimension, the old bound and the new bound.
- The output of that folder's full driver, run from a fresh copy of the repository, ending in exit 0.
- Any change to a checker, in its own commit, with the reason for it.

A bound counts only after the shipped checker verifies it. A solver status or a floating-point residual is not evidence.

## References

- Deep Bhattacharjee, Ushashi Bhattacharya, Priyabrata Mandal and Shounak Bhattacharya, The sphere packing problem in dimension 4 and the twenty-four-cell conjecture, arXiv:2609.25120.
- Christine Bachoc and Frank Vallentin, New upper bounds for kissing numbers from semidefinite programming, J. Amer. Math. Soc. 21 (2008), 909-924.
- Henry Cohn, David de Laat and Andrew Salmon, [Three-point bounds for sphere packing](https://arxiv.org/abs/2206.15373).
- Henry Cohn and Noam Elkies, New upper bounds on sphere packings I, Ann. of Math. 157 (2003), 689-714.

## Other GitHub repositories

- [anaxia-research/d4-voronoi-cells](https://github.com/anaxia-research/d4-voronoi-cells)
- [alexlegeartis/SpherePackingUpperBounds](https://github.com/alexlegeartis/SpherePackingUpperBounds), Kravatskiy's computer-assisted upper bounds, the source of the best published values in the table above
