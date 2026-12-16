# How the proof works

Start with [EndStatement.lean](../EndStatement.lean) for the density theorem
and [PaperStatements.lean](../PaperStatements.lean) for the related results.
[SpherePacking.lean](../SpherePacking.lean) connects these statements to the
proofs. To see how the arguments fit together, read the last line of the
proof of `sharp_optimality` in [SharpOptimality](../SpherePacking/Theorems/SharpOptimality.lean).
It supplies three results to [DensityAssembly](../SpherePacking/Density/DensityAssembly.lean).
They concern the signs of cell scores, the weighted count of neighbors
and the pairing argument for nearly sharp configurations. The
[paper index](INDEX.md) links individual estimates to the Lean declarations.
For instructions on reproducing the checks, see [VERIFYING.md](VERIFYING.md).

## Why eight units of volume suffice

Let $\Lambda\subseteq\mathbb R^4$ be a set of centers at pairwise distance
at least two. Write
$B_r(y)$ for the closed ball of radius $r$ about $y$. The cubic count at
$p\in \Lambda$ is

$$
B_\Lambda(p)=\sum_{q\in \Lambda\setminus\{p\}}
\left(\frac{\max(0,\sqrt{8}-\lVert q-p\rVert)}{\sqrt{8}-2}\right)^3.
$$

Each contact contributes one. Only neighbors closer than $\sqrt{8}$
contribute, so separation makes the sum finite. For every finite
$X\subseteq \Lambda$, [FiniteEstimate](../SpherePacking/Theorems/FiniteEstimate.lean) gives

$$
8|X|\le 8|X|+\frac16\sum_{p\in X}(24-B_\Lambda(p))
\le \operatorname{vol}\left(\bigcup_{p\in X}B_{\sqrt{2}}(p)\right).
$$

The cell argument below first gives the second inequality with $B_X(p)$.
Since $B_X(p)\le B_\Lambda(p)$, including the neighbors outside $X$ only
decreases the correction. The first
inequality follows from the pointwise bound $B_\Lambda(p)\le 24$.

Take $X=\Lambda\cap B_{t+1}(y)$ with $t>0$. This includes every center whose
unit ball meets $B_t(y)$, even at tangency. The enlarged balls lie in
$B_{t+1+\sqrt{2}}(y)$. Each unit ball has volume $\pi^2/2$, so the covered
fraction in $B_t(y)$ is at most

$$
\frac{(\pi^2/2)|X|}{\operatorname{vol} B_t(y)}
\le \frac{\pi^2}{16}\left(1+\frac{1+\sqrt{2}}{t}\right)^4.
$$

Taking $X=\Lambda\cap B_t(y)$ instead bounds the number of centers per unit
volume by $(1+\sqrt{2}/t)^4/8$. [PackingWindow](../SpherePacking/Density/PackingWindow.lean)
and [WindowLimit](../SpherePacking/Density/WindowLimit.lean) take the supremum over $y$ at
each radius and then the upper limit as $t$ tends to infinity. Neither
bound requires periodicity or the existence of a density limit.

## The count and its equality case

Suppose $B_\Lambda(p)\ge 24$. Keep only the neighbors of positive weight.
The [radial argument](../SpherePacking/LocalCount/Radial.lean) multiplies each gap
$\sqrt{8}-\lVert q-p\rVert$ by $(24/B_\Lambda(p))^{1/3}$. This moves the
neighbors outward along their rays until their total weight is exactly
24. Separation persists because the permitted cosine between two
directions increases weakly with either radius on $[2,\sqrt{8}]$.

[Count78](../SpherePacking/LocalCount/Count78.lean) bounds the number of
neighbors of positive weight by 78.
[PreferredCount](../SpherePacking/LocalCount/PreferredCount.lean) selects
the nearest 24 and calls the other sites omitted. Write $D$ for the total
weight of the omitted sites and $\sigma$ for the sum of the excesses of the
24 inner radii over two. Since the total weight is exactly 24, $D$ is also
the total weight lost by the inner sites relative to 24 contacts.

The argument at mass 24 has three parts.

**1. Bound the missing mass.**
[Dispersion](../SpherePacking/LocalCount/Dispersion.lean) gives $D<0.16$.
Write $E$ for the sum of the positive excesses of the inner cosines
over $1/2$, counting each pair once.
[Angular](../SpherePacking/LocalCount/Angular.lean) gives
$E\le 9\sigma/4$. The [marked inequality](../SpherePacking/LocalCount/AngularBase.lean)
gives a competing lower bound. For each omitted site $e$ write $b_e$ for
the cube root of its weight. Assign [marks](../SpherePacking/LocalCount/Marks.lean)
$a_e=b_e/\max(0.58,\sqrt{\sum_f b_f^2})$ and let $n=\sum_e a_e^2$.
Then $n\le1$, $D^2\le 0.20^2 n^3$ and
$E>0.13559-0.155143(1-n)$.
[RowTwo](../SpherePacking/LocalCount/RowTwo.lean) bounds $n$ from below by
$5.45D+0.1063$ on $[0.02,0.08]$ and by $3.95D+0.225$ on $[0.08,0.16]$.
The corresponding radial bounds [`first` and `second`](../SpherePacking/LocalCount/Dispersion.lean#L165)
are $\sigma\le0.285D$ and $\sigma\le0.294D$. With these substitutions
both bounds for $E$ are affine in $D$. On each interval the lower
bound from the marked inequality exceeds the upper bound at both
endpoints, hence throughout the interval.
Thus $D<0.02$ and $\sigma\le 0.27803D<0.0055606$.

**2. Locate the omitted weight.**
Sum the [kernel](../SpherePacking/LocalCount/CountBase.lean) of degrees 1
through 5 over all ordered pairs of inner directions, including the
diagonal. The resulting [harmonic sum](../SpherePacking/LocalCount/CountAngular.lean)
$\mathcal M$ satisfies
$\mathcal M\le E+0.000407\le 9\sigma/4+0.000407$.
Suppose $\sigma\ge 10^{-4}$. Set $y=(\sigma/0.27803)^{1/3}$.
Then $\sum_e b_e^3=D\ge y^3>0$.

* **One large contribution.** If some $b_e\ge 0.97y$, separation bounds
  all 24 cosines with that direction. The
  [single-site estimate](../SpherePacking/LocalCount/CountSingle.lean)
  uses a degree-five polynomial that is nonpositive on the allowed
  interval of cosines. It gives
  $\mathcal M\ge 4.5 h^2$, where
  $h=0.97\cdot0.2057y-(0.0055606)^2/8$.
* **Many smaller contributions.** If every $b_e<0.97y$, the bound on
  $\sum_e b_e^3$ forces $\sum_e b_e^2\ge 1.13y^2$. To see this,
  write $v=\max_e b_e/y$. For $v\le 0.88$ use
  $y^3\le \sum_e b_e^3\le 0.88y\sum_e b_e^2$. For larger $v$,
  separate one largest contribution. The remaining squares sum to
  at least $(1-v^3)^{2/3} y^2$, and
  $v^2+(1-v^3)^{2/3}\ge 1.13$ on $[0.88,0.97]$.
  [CountBottom](../SpherePacking/LocalCount/CountBottom.lean) assigns
  depths $h_e=\max(0,0.2057b_e-\sigma^2/8)$, each at most $11/200$.
  A positive depth bounds every cosine with an inner direction by
  $\sqrt8/4-h_e$. A zero depth contributes nothing and requires no
  such bound. The radius at $e$ is at most $\sqrt8-4h_e$.
  The [exterior estimate](../SpherePacking/LocalCount/CountExterior.lean)
  now gives $\mathcal M\ge 3.7\sum_e h_e^2$. Apply
  $h_e^2\ge 0.999(0.2057b_e)^2-1000\sigma^4/64$ and use that at most
  $78-24=54$ sites were omitted.

In each case, [Bottom](../SpherePacking/LocalCount/Bottom.lean) checks a
cubic inequality over the full interval $0.0711\le y\le 0.2715$.
The lower bound exceeds $9\sigma/4+0.000407$ by at least $10^{-7}$.
Hence $\sigma<10^{-4}$.

The exterior estimate uses a [positive semidefinite kernel](../SpherePacking/LocalCount/CountJoint.lean)
of degrees 1 through 7. For distinct omitted sites the interaction
factors as $h_e h_f$ times a polynomial in the cosine and the two
normalized depths $h_e/\Delta,h_f/\Delta$, with $\Delta=11/200$.
The polynomial is affine in each depth when the other is fixed.
A pair with both depths at least $\Delta/2$ has cosine at most
$0.73$. The general bound is $0.75$.
[CountExterior](../SpherePacking/LocalCount/CountExterior.lean) uses
these two regions and symmetry to reduce the test to
[six corner polynomials](../SpherePacking/LocalCount/CountCorners.lean).
Including the diagonal, the sum over the omitted sites is at most
$3.7201\sum_e h_e^2$. Each of the two mixed sums is at most
$-6\tau\sum_e h_e^2$, where $\tau=681624560443/1099511627776$.
The full sum is nonnegative, so
$\mathcal M\ge(12\tau-3.7201)\sum_e h_e^2\ge 3.7\sum_e h_e^2$.

**3. Force exact contacts.**
[CreditComplete](../SpherePacking/Pairing/CreditComplete.lean) and
[LineMatch](../SpherePacking/AngularRigidity/LineMatch.lean) pair the 24
directions and align them with the vertices of a regular 24-cell.
The tangent estimate assigns each pair of rows a
[price](../SpherePacking/AngularRigidity/PinRows.lean) determined by
inner products. Exchanging the rows or reversing either row preserves
the price. Only seven classes have nonzero prices.
[PinChecks](../SpherePacking/AngularRigidity/PinChecks.lean)
checks the block identity for all $24^2$ ordered pairs of vertices.
[PinTangent](../SpherePacking/AngularRigidity/PinTangent.lean) bounds the
sum of squared errors after alignment by $100\sigma^2$.
This limits how far inward any omitted site can lie.
[PinDirect](../SpherePacking/AngularRigidity/PinDirect.lean) gives
$\sigma\le D\le54(52\sigma)^3$. Since $\sigma<10^{-4}$, this forces
$\sigma=D=0$. The alignment is exact and all 24 sites are contacts.

An initial count above 24 would have moved every neighbor strictly
beyond contact. [CountPhysical](../SpherePacking/LocalCount/CountPhysical.lean)
gives the bound and the precise equality criterion for the positive support.

### Reading one certificate

The dispersion estimate, the marked inequality and the harmonic
upper bound each need an inequality in the six pairwise cosines of four
directions. [CountAll](../SpherePacking/LocalCount/CountAll.lean) supplies
all three. To follow the marked inequality, start with
[CountFourthII](../SpherePacking/LocalCount/CountFourthII.lean), which collects 23 proofs of
nonnegativity. The label `II` identifies the marked certificate.
[PaymentPortfolio](../SpherePacking/Quartets/PaymentPortfolio.lean) combines
the terms using the constraints on the six cosines.
[PaymentIIBound](../SpherePacking/Quartets/PaymentIIBound.lean) bounds the expression with this
nonnegative correction added. [PaymentFourth](../SpherePacking/Quartets/PaymentFourth.lean)
drops the correction and uses the polynomial expansion to obtain the
required inequality.

The coefficient and matrix files supply candidate witnesses.
[CountGramDigits](../SpherePacking/Gram/CountGramDigits.lean) packs two rows
of nonnegative integers in opposite orders. The middle digit of their
product gives the dot product because the size bounds exclude carries.
[CountGramSound](../SpherePacking/Gram/CountGramSound.lean) checks a positive scale $c$
and a symmetric residual $R=cG-ZZ^{\mathsf{T}}$ satisfying
$R_{ii}\ge\sum_{j\ne i}|R_{ij}|$. Thus $R$ and $G$ are positive
semidefinite. [CountSeedGood](../SpherePacking/Positivity/CountSeedGood.lean) connects the
integer calculation to the real polynomial. The proof checks the supplied
numbers independently of the search that produced them.

**From features to the pair kernel.**
[`canonical`](../SpherePacking/Spinors/SpinFrame.lean#L117) puts two frames in
standard coordinates. [`sliced_model` and `weighted_model`](../SpherePacking/Spinors/SpinModel.lean#L142)
express a feature in these coordinates as a product of powers of three
quadratics and identify its central coefficient after scaling by $(n!)^2$,
where $n$ is the sum of the three exponents. The operator
$X\,d/dX-n$ makes the coefficient of $X^n$ vanish
([`shift_center`](../SpherePacking/Spinors/SpinEuler.lean#L29)).
This gives a recurrence [`weighted_rec`](../SpherePacking/Spinors/SpinRecurrence.lean#L96)
that removes one or two factors at a time.
[`advance`](../SpherePacking/Spinors/SpinRecCheck.lean#L35) verifies each step.
[SpinCheck](../SpherePacking/Spinors/SpinCheck.lean) compares
the resulting coefficients with the stored table by cross multiplication.
[`tableBlock_pos`](../SpherePacking/Spinors/SpinTable.lean#L68) transfers
positivity to the checked table.

**From coefficients to a uniform bound.**
The quartet residual has total degree at most 16 in six variables, so
there are $\binom{22}{6}=74613$ possible monomials. Lean computes the
coefficients over a common denominator. For the marked certificate,
[`paid`](../SpherePacking/Quartets/PaymentIIBound.lean#L12) uses 1,664 bits per
coefficient in this computation and 1,088 bits for a second array.
[`target_bound`](../SpherePacking/Quartets/PaymentTarget.lean#L17) checks the
size bounds, widens the second array and restores the scale to prove
equality. It then uses the narrower array to bound the residual.
After mapping each interval to $[-1,1]$, the proof converts the polynomial
to products of Chebyshev polynomials. Each product has absolute value at
most one, so the sum of the absolute values of the new coefficients
bounds the residual throughout the box.

For triples, the proof tests a bound $R\le e$ using Bernstein coefficients
of $e-R$ in degree 16 in each variable. The calculation rounds the
scaled coefficients down to integers. [`wide_lower`](../SpherePacking/Bernstein/BernWide.lean#L10)
proves that the result is a lower bound.
At each midpoint subdivision the calculation rounds the successive
averages down again. [`floor_mid`](../SpherePacking/Bernstein/BernValue.lean#L42)
shows that this preserves lower bounds. Nonnegative entries suffice
on every box that survives the
[geometric exclusions](../SpherePacking/Bernstein/BernRegion.lean).

The [one-variable test](../SpherePacking/LocalCount/CountInterval.lean)
changes variables by $y=(dx-a)/(b-dx)$ on $[a/d,b/d)$, where $d>0$.
Clearing the positive denominator leaves a polynomial in $y\ge0$.
It suffices that its coefficients be nonnegative. For the site budget,
[`capInt_sign`](../SpherePacking/LocalCount/Count78.lean#L33) applies the
test on four successive intervals and checks the last endpoint directly.

## The cell scores

[CellPartition](../SpherePacking/Geometry/CellPartition.lean) partitions the open
$\sqrt{2}$-neighborhood of $X$ into sectors. Passing to closed balls
preserves volume. In [SectorAccount](../SpherePacking/Geometry/SectorAccount.lean) each
sector's volume and angle fractions share a common nonnegative factor.
The vertex fractions sum to one at each site. The edge fractions sum to
at most one at each unordered edge. If every full cell has nonnegative
score, summing the scores with these factors gives a volume of at least

$$
12|X|-\frac13\sum_{\{p,q\}\subseteq X} w(\lVert p-q\rVert)
= 8|X|+\frac16\sum_{p\in X}(24-B_X(p)),
$$

where $w$ is the summand in the cubic count and the first sum runs over
unordered pairs of distinct sites. [Account](../SpherePacking/Geometry/Account.lean) proves
the identity with all slack terms retained. [LowerSigns](../SpherePacking/CellInequalities/LowerSigns.lean)
treats cells with at most three sites.

For four and five sites Section 5 uses a common
[angular comparison](../SpherePacking/CellInequalities/ScalarComparison.lean).
For four sites [FourDouble](../SpherePacking/Geometry/FourDouble.lean)
expresses the cell score as twice the score of a pyramid over a tetrahedron.
For five sites [FanScore](../SpherePacking/CellInequalities/FanScore.lean)
bounds the score below by the sum of the scores of five such pyramids.
Split each pyramid into simplices by choosing successively a triangular
face and an edge of its base. A chain of these nested faces is a flag.
[FlagPairProof](../SpherePacking/CellInequalities/FlagPairProof.lean) combines
the charges at the two endpoints of the edge with the credit at its midpoint.
After division by volume, the resulting score depends only on four successive
squared radii $x_1 < x_2 < x_3 < x_4$.

[FourSiteSigns](../SpherePacking/CellInequalities/FourSiteSigns.lean) evaluates
the reference score at $(1,4/3,3/2,2)$ as zero.
[ScalarAssembly](../SpherePacking/CellInequalities/ScalarAssembly.lean) compares
the general score to this value by bounding the integrand before taking
the angular average. Section 9 gives the polynomials and their
[sign checks](INDEX.md#section-96-polynomial-data-and-sign-checks).

The comparison supplies a lower bound that we must average over flags.
[AverageNested](../SpherePacking/CellInequalities/AverageNested.lean)
averages first over edges of a triangle and then over triangular faces
of a tetrahedron. For four sites $x_4=2$, so the constant term
$-(2-x_4)(5x_4-8)/80$ in the resulting bound vanishes and the
remaining term is nonnegative. For five sites the constant term
can be negative. [AverageTransfer](../SpherePacking/CellInequalities/AverageTransfer.lean)
proves that the barycentric average of the bounds over all five tetrahedral
faces is nonnegative. [CellSigns](../SpherePacking/CellInequalities/CellSigns.lean)
combines all five cases. The proof uses Mathlib's
[bounds on $\pi$](../SpherePacking/CellInequalities/PiBounds.lean) and checks
the nonnegativity of $\Lambda$, $\Upsilon$ and $G$ directly from
[their Bernstein coefficients](../SpherePacking/CellInequalities/PolyLow.lean).

## Attainment and periodic equality

After an orthogonal change of coordinates, $\sqrt{2}D_4$ consists of
the all-even and all-odd integer grids. [D4Cubes](../SpherePacking/Density/D4Cubes.lean)
counts each grid using half-open cubes of volume 16.
[D4Attainment](../SpherePacking/Density/D4Attainment.lean) and
[DensityAttained](../SpherePacking/Density/DensityAttained.lean) give the two limiting
densities $\pi^2/16$ and $1/8$.

For disjoint open balls of radius $a>0$,
[PackingConventions](../SpherePacking/Theorems/PackingConventions.lean) divides distances by
$a$ and uses the fact that spheres have volume zero.
[AllBalls](../SpherePacking/Theorems/AllBalls.lean) gives the same maximum covered fraction
even when all windows are centered at the origin.

If a periodic packing has $m$ translation orbits and one center with
deficit $\delta=24-B_\Lambda(p)>0$, [PeriodicPatch](../SpherePacking/Density/PeriodicPatch.lean)
improves the volume per center to $8+\delta/(6m)$ at the cost of a fixed
enlargement of the window. This makes both upper density bounds strict.
Equality in either bound therefore forces a regular contact shell at every
center. [RootWalk](../SpherePacking/Density/RootWalk.lean) propagates a single lattice
frame, and [D4Rigidity](../SpherePacking/Density/D4Rigidity.lean) excludes extra centers
using the covering radius $\sqrt{2}<2$.

[FiniteDeletion](../SpherePacking/Theorems/FiniteDeletion.lean) explains the restriction to
periodic maximizers. Deleting the origin from the lattice preserves both
densities and destroys periodicity.
