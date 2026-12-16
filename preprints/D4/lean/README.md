# The sphere packing problem in dimension 4: a Lean 4 formalization

This formalization accompanies [*The sphere packing problem in dimension 4*](../sphere-packing-dimension-4.pdf).
It proves that the greatest possible density of a packing of congruent balls
in four dimensions is $\pi^2/16$. The $D_4$ lattice attains this value.
For unit balls, the formalization identifies all periodic maximizers
as isometric copies of $\sqrt{2}D_4$. Rescaling gives the corresponding
statement for every positive radius.

**Start with [`EndStatement.lean`](EndStatement.lean).**
The file defines a packing, the two densities, periodicity and the scaled
lattice. It imports only Mathlib and contains no proofs. Read it first.

[`PaperStatements.lean`](PaperStatements.lean) imports only `EndStatement`.
It states the main theorem in the paper's three parts, the local count and
its equality case, and two consequences. [`SpherePacking.lean`](SpherePacking.lean)
proves every proposition in both files.

| Status | Result | Statement |
|---|---|---|
| Proved for every packing | Sharp upper density and center density, with attainment | [`EndStatement.lean`](EndStatement.lean) |
| Proved for periodic packings | Equality in either bound characterizes the lattice | [`EndStatement.lean`](EndStatement.lean) |
| Proved | Theorem 1.1(a), (b) and (c), including the two finite inequalities | [`PaperStatements.lean`](PaperStatements.lean) |
| Proved | Proposition 2.1, including the regular 24-cell at equality | [`PaperStatements.lean`](PaperStatements.lean) |
| Proved | The example with one ball deleted and the result for open balls of any common positive radius | [`PaperStatements.lean`](PaperStatements.lean) |

A *statement* is a definition of a proposition. A *theorem* is a Lean
declaration that proves it. For example, `PaperStatements.Theorem_1_1`
is proved by `SpherePacking.theorem_1_1`.

Lean and Mathlib are pinned at `v4.33.1`.

## The four claims

| Claim in `EndStatement` | Meaning for unit balls | Theorem in `SpherePacking` |
|---|---|---|
| `OptimalDensity` | The greatest upper density is $\pi^2/16$. | `optimal_density` |
| `OptimalCentreDensity` | The greatest upper number of centers per unit volume is $1/8$. | `optimal_centre_density` |
| `Attainment` | The lattice $\sqrt{2}D_4$ attains both maxima. | `attainment` |
| `PeriodicUniqueness` | A periodic packing attains either maximum if and only if it is an isometric copy of $\sqrt{2}D_4$. | `periodic_uniqueness` |

The first claim uses these definitions from [`EndStatement.lean`](EndStatement.lean).

```lean
abbrev Space := EuclideanSpace ℝ (Fin 4)

def Packing (X : Set Space) : Prop :=
  X.Pairwise fun x y => 2 ≤ dist x y

def fraction (X : Set Space) (y : Space) (t : ℝ) : ℝ :=
  volume.real (closedBall y t ∩ ⋃ x ∈ X, closedBall x 1) /
    volume.real (closedBall y t)

def density (X : Set Space) : ℝ :=
  limsup (fun t : ℝ => ⨆ y : Space, fraction X y t) atTop

def OptimalDensity : Prop :=
  IsGreatest (density '' {X : Set Space | Packing X}) (π ^ 2 / 16)
```

**How to read the density.** At each radius $t$, take the supremum of
the covered fraction over all window centers $y$. Then take the upper
limit as $t$ tends to infinity. The center may change with the radius.
The definition applies even if a limiting density does not exist.
`IsGreatest` says both that every packing satisfies the bound and that
some packing attains it.

**The equality case.** The lattice consists of the integer vectors of even
coordinate sum multiplied by $\sqrt{2}$. Its minimum separation is two.
A packing is periodic here if its translation symmetries have finitely many
orbits on the centers. Only the fourth claim restricts the competing
packings in this way.

## Why uniqueness requires a hypothesis

Uniqueness among all maximizers is false for these densities.
`SpherePacking.one_hole` proves that removing the origin from the lattice
preserves both densities. The resulting packing is nonperiodic and is
not an isometric copy of the lattice.

## What a reader must trust

* For the four claims, read [`EndStatement.lean`](EndStatement.lean).
  For an additional result, read the corresponding definition in
  [`PaperStatements.lean`](PaperStatements.lean) and the definitions it uses.
* Check how [`SpherePacking.lean`](SpherePacking.lean) assigns a proof to
  each proposition. The [build file](lakefile.toml), [dependency lock](lake-manifest.json)
  and [toolchain](lean-toolchain) specify the Lean environment.
* Verification relies on Lean's kernel, the installed toolchain and
  external libraries, including Mathlib's definitions. The only axioms
  used by the public theorems are `propext`, `Classical.choice` and `Quot.sound`.

Four coefficient files and 26 matrix files supply candidate witnesses.
Lean proves the identities and inequalities they must satisfy. No solver output, private repository,
previous build or separate numerical check is required.

## How to check it

From this directory, run

```sh
scripts/check.sh
```

Use a POSIX shell, Python 3.11 or later, Git, and Lean and Lake through elan.
The first installation needs network access. Allow several hours and
space for the libraries and about 12 GB of local proof files.

The script checks the inventory, fetches the locked dependencies, compiles
the proof, audits the declarations and submits them to the Lean kernel
again at trust level zero. It then compares two theorem types and four definitions
with a separate specification and traces dependencies into the libraries.
Require exit zero. [Verification instructions](docs/VERIFYING.md) give
the individual commands, expected results and how to resume after a stop.
The default is one worker. The [optional worker map](../worker-map.json)
lets the driver [share six workers](docs/VERIFYING.md#worker-settings)
among modules whose dependencies have already compiled.

For a quick inventory check, run `scripts/check.sh sources`. To check the
two files of statements alone after installing the dependencies, run
`lake build EndStatement PaperStatements`. Neither step checks their proofs.

## Security considerations

Lake downloads and runs code from the pinned dependencies. The Mathlib
cache supplies compiled files. Lean executes tactics and macros during
elaboration. Inspect the [scripts](scripts/) and build configuration before
running them, and use an isolated environment for unfamiliar code.

## How to find an item of the paper

The [index](docs/INDEX.md) maps the paper's numbering to statements,
proofs and supporting lemmas. For example, for equation (1) read
`Theorem_1_1_a`, then `theorem_1_1_a`, then
[`finite_volume`](SpherePacking/Theorems/FiniteEstimate.lean#L38).
The count there includes neighbors outside the finite set.

## How the density bound is proved

Enlarge the unit balls at any finite set of centers to radius $\sqrt{2}$.
Their union has volume at least eight times the number of centers.
For a window of radius $t$, the centers of all unit balls meeting it are
within distance $t+1$ of its center. The enlarged balls therefore lie in
a window of radius $t+1+\sqrt{2}$. A unit ball has volume $\pi^2/2$,
so the covered fraction is at most

$$
\frac{\pi^2}{16}\left(1+\frac{1+\sqrt{2}}{t}\right)^4.
$$

The estimate is uniform in the window center. The extra term in the
[finite inequality](SpherePacking/Theorems/FiniteEstimate.lean) measures
how far the weighted neighbor counts fall short of 24.
The [proof guide](docs/PROOF.md) explains the bound of 24. After radial
rescaling, one marked inequality controls the total weight outside the
nearest 24 sites. A second step tests either one large contribution or
the sum of squared depths of all those outer sites. The guide also explains
how cell scores control volume and how periodicity forces equality at
every center of a maximizing packing.

## How the files are laid out

| Path | Contents |
|---|---|
| [`EndStatement.lean`](EndStatement.lean) | The four claims and all the definitions they use |
| [`PaperStatements.lean`](PaperStatements.lean) | Further statements in the notation and numbering of the paper |
| [`SpherePacking.lean`](SpherePacking.lean) | Theorems proving the statements in both files |
| [`SpherePacking/`](SpherePacking/) | The proof library, organized by subject, with the numerical inputs beside their readers |
| [`docs/INDEX.md`](docs/INDEX.md) | Guide by section of the paper |
| [`docs/PROOF.md`](docs/PROOF.md) | Guide to the argument and the exact certificates |
| [`docs/VERIFYING.md`](docs/VERIFYING.md) | Build, kernel replay and independent checks |
| [`scripts/`](scripts/) | Build driver, [source manifest](scripts/manifest.json) and Lean audit programs |

## License and attribution

The repository uses the [Apache 2.0 license](../../../LICENSE). The following notice covers the angular certificate used in the local count.

The formalization uses polynomial data derived from the angular certificate of David de Laat, Nando M. Leijenhorst and Willem H. H. de Muinck Keizer. See their [paper](https://arxiv.org/abs/2404.18794v2) and [data and scripts](https://doi.org/10.4121/74ce1c25-6fca-4680-8a36-e9c18e7e9594). The Lean development checks the required identities and inequalities. The data record specifies the MIT license. Copyright belongs to the authors named above.

The infinitesimal rigidity argument is related to Tejasvi Singh Tomar's [work on the 24-cell](https://hexagonmath.org/2611.00390v2). The formalization uses an integer certificate for its tangent estimate.

<details>
<summary>MIT license for the angular certificate data</summary>

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

</details>
