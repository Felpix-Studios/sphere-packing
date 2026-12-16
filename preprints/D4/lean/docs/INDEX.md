# From the paper to Lean

The numbers below refer to [*The sphere packing problem in dimension 4*](../../sphere-packing-dimension-4.pdf).
For a short account of how the parts fit together, see the [proof guide](PROOF.md).
The tables link each public statement to its proof and identify the declarations
used for intermediate estimates. Several rows combine results from different
files to obtain the displayed formula in the paper.

## Section 1. The density problem

[EndStatement.lean](../EndStatement.lean) defines packings, the two upper
densities and the lattice using only Mathlib. [PaperStatements.lean](../PaperStatements.lean)
uses these definitions in the notation of the paper. [SpherePacking.lean](../SpherePacking.lean)
proves all eleven public statements in the namespace `SpherePacking`.

| Claim for unit balls | Statement in `EndStatement` | Public theorem |
|---|---|---|
| Maximum upper density $\pi^2/16$ | [`OptimalDensity`](../EndStatement.lean#L49) | [`optimal_density`](../SpherePacking.lean#L16) |
| Maximum upper number of centers per unit volume $1/8$ | [`OptimalCentreDensity`](../EndStatement.lean#L53) | [`optimal_centre_density`](../SpherePacking.lean#L19) |
| Both maxima attained by $\sqrt{2}D_4$ | [`Attainment`](../EndStatement.lean#L57) | [`attainment`](../SpherePacking.lean#L22) |
| Equality in either bound characterizes the lattice up to isometry among periodic packings | [`PeriodicUniqueness`](../EndStatement.lean#L62) | [`periodic_uniqueness`](../SpherePacking.lean#L25) |

| Paper | Statement in `PaperStatements` | Public theorem |
|---|---|---|
| Theorem 1.1(a), inequality (1) | [`Theorem_1_1_a`](../PaperStatements.lean#L23) | [`theorem_1_1_a`](../SpherePacking.lean#L28) |
| Theorem 1.1(b), inequality (2) and both density bounds | [`Theorem_1_1_b`](../PaperStatements.lean#L30) | [`theorem_1_1_b`](../SpherePacking.lean#L31) |
| Theorem 1.1(c), attainment and periodic uniqueness | [`Theorem_1_1_c`](../PaperStatements.lean#L37) | [`theorem_1_1_c`](../SpherePacking.lean#L36) |
| Theorem 1.1, all three parts | [`Theorem_1_1`](../PaperStatements.lean#L39) | [`theorem_1_1`](../SpherePacking.lean#L39) |
| Proposition 2.1, inequality (3) and its equality case | [`Proposition_2_1`](../PaperStatements.lean#L52) | [`proposition_2_1`](../SpherePacking.lean#L43) |
| Section 6.3, deleting the origin | [`OneHole`](../PaperStatements.lean#L58) | [`one_hole`](../SpherePacking.lean#L71) |
| Section 1, disjoint open balls of any common positive radius with windows centered at the origin | [`OpenBalls`](../PaperStatements.lean#L64) | [`open_balls`](../SpherePacking.lean#L73) |

For the unrestricted upper bound in expanded form, see [`upper_bound`](../SpherePacking/Theorems/SpherePacking4.lean#L19).
For the proof of both maxima, [`sharp_optimality`](../SpherePacking/Theorems/SharpOptimality.lean#L15) applies
[`assembly`](../SpherePacking/Density/DensityAssembly.lean#L77) to the cell signs, the count inequalities and the pairing law.

## Section 2. The cubic count

Proposition 2.1 follows from [`local_count_checked`](../SpherePacking/LocalCount/CountPhysical.lean#L31) on a finite
patch. The identity [`ambient_eq`](../SpherePacking/Theorems/FiniteEstimate.lean#L21) equates the count on that patch
to the one in the whole packing. Points at distance $\sqrt8$ contribute zero.

| Step | Lean argument |
|---|---|
| 2.1. Site budget | [`count78`](../SpherePacking/LocalCount/Count78.lean#L118) gives at most 78 neighbors of positive weight. |
| 2.2. Exact normalization | [`capPair`](../SpherePacking/LocalCount/Radial.lean#L67) bounds the cosine in (2.1). [`rescale`](../SpherePacking/LocalCount/Radial.lean#L129) reduces to mass 24, [`nearest`](../SpherePacking/LocalCount/Radial.lean#L156) selects the nearest 24 sites and [`low`](../SpherePacking/LocalCount/Dispersion.lean#L125) bounds the omitted mass. |
| 2.3. Angular excess | [`cost`](../SpherePacking/LocalCount/Dispersion.lean#L148) relates lost mass to radial excess. [`nine`](../SpherePacking/LocalCount/Neighbors.lean#L110) bounds the projected neighbor count used by [`angularUpper`](../SpherePacking/LocalCount/Angular.lean#L15). |
| 2.4. Marked inequality | [`lineII` and `lineIIb`](../SpherePacking/LocalCount/RowTwo.lean#L15) give two linear lower bounds for the same marked quantity. [`shortII`](../SpherePacking/LocalCount/RowTwo.lean#L54) combines them with the angular excess bound to prove $D<0.02$, $\sigma\le 0.27803 D$ and $\sigma<0.0055606$. |
| 2.5. Two cases at exact mass | [`deepCap`, `deepRad` and `deepSq`](../SpherePacking/LocalCount/CountBottom.lean#L38) control the depths of omitted sites. [`bottom`](../SpherePacking/LocalCount/Bottom.lean#L178) uses either one deep site or the sum of squared depths to give $\sigma<10^{-4}$. |
| 2.6. Small excess | [`exterior_inward`](../SpherePacking/AngularRigidity/PinHull.lean#L86) and [`pinned`](../SpherePacking/AngularRigidity/PinDirect.lean#L85) force all the weight onto the 24 contacts. [`cubic`](../SpherePacking/LocalCount/PreferredCount.lean#L75) rules out a count above 24. |

The theorem [`normalized`](../SpherePacking/LocalCount/PreferredCount.lean#L49) gives the argument at mass 24.
The inputs of [`Inputs.reduce`](../SpherePacking/LocalCount/CountReduced.lean#L47) come from Sections 7 and 8.

## Sections 3 and 4. Sectors and volume

| Paper | Lean argument |
|---|---|
| Proposition 3.1(a) | [`legal.indep` and `legal.card_le`](../SpherePacking/Geometry/CellObtuse.lean#L100) bound a label by five sites. [`legal.centre` and `Centre.outside`](../SpherePacking/Geometry/CellCentre.lean#L60) locate the circumcenter and exclude other sites. |
| Proposition 3.1(b,c) | [`sectors_eq`](../SpherePacking/Geometry/CellPartition.lean#L112) and [`sectors_pairwise`](../SpherePacking/Geometry/CellPartition.lean#L118) give the partition. [`sector_nearest`](../SpherePacking/Geometry/CellPartition.lean#L84) retains all nearest sites. [`Mix.unique_endpoint`](../SpherePacking/Geometry/CellDual.lean#L133) handles a positive endpoint coefficient. |
| Proposition 4.1(a), formula (4) | [`fullScore`](../SpherePacking/Geometry/CellAngles.lean#L28) defines the full-cell score. [`score_factor`](../SpherePacking/Geometry/SectorAccount.lean#L58) scales it to a sector. |
| Proposition 4.1(b) | [`charge_sum`](../SpherePacking/Geometry/AngleSum.lean#L66) counts each vertex once and [`credit_sum`](../SpherePacking/Geometry/AngleSum.lean#L78) counts each edge at most once. [`identity`](../SpherePacking/Geometry/Account.lean#L78) retains the slack terms. [`finiteDeficit`](../SpherePacking/Geometry/SectorAccount.lean#L98) gives the volume bound. |

Theorem 1.1(a) uses the ambient count even for a finite subset.
The proof of [`finite_volume`](../SpherePacking/Theorems/FiniteEstimate.lean#L38) shows how adding the missing
neighbors decreases the correction.

## Section 5. The full-cell inequalities

Proposition 5.1 is [`cell_signs`](../SpherePacking/CellInequalities/CellSigns.lean#L64). The proof uses [`lowerSigns`](../SpherePacking/CellInequalities/LowerSigns.lean#L105)
for one to three sites. For both larger sizes it uses the same comparison,
proved in Section 9. In [FlagScalar](../SpherePacking/CellInequalities/FlagScalar.lean),
`a`, `b`, `c` and `d` denote $x_1,x_2,x_3,x_4$, and `score` is $\varphi$.

| Paper | Lean argument |
|---|---|
| Section 5.2, (5.1) | [`four_double`](../SpherePacking/Geometry/FourDouble.lean#L113) expresses the four-site score as twice a pyramid score. |
| Lemma 5.2, (5.2) | [`Spans.volume`](../SpherePacking/CellInequalities/SplitBody.lean#L109) gives the volume factor. [`child_cmp`](../SpherePacking/CellInequalities/SplitPartition.lean#L56) distinguishes the pieces. [`labelled_children`](../SpherePacking/CellInequalities/SplitScore.lean#L55) sums the scores after splitting. |
| Lemma 5.3, (5.3) and (5.4) | [`average`](../SpherePacking/CellInequalities/AverageWeights.lean#L30) gives the weighted squared distances and [`pyth`](../SpherePacking/Geometry/CellCentre.lean#L37) the Pythagorean identity. [`erased_centre`, `gap_linear`, `gap_bound` and `height_le`](../SpherePacking/CellInequalities/AverageWeights.lean#L47) compare a face with a facet. |
| Lemma 5.4, (5.5) | [`pair_data`](../SpherePacking/CellInequalities/SplitPair.lean#L35) supplies the flag geometry. [`anglePair`](../SpherePacking/CellInequalities/FlagPairProof.lean#L11) combines the two endpoint charges with the midpoint credit. |
| Proposition 5.5, (5.6) | [`pyramid_eq`](../SpherePacking/CellInequalities/PyramidFlags.lean#L40) writes the pyramid score as volume times the weighted average [`nested`](../SpherePacking/CellInequalities/AverageSum.lean#L14). |
| Lemma 5.6 | [`weight_eq`, `moment_eq`, `raw_sum` and `weighted_sum`](../SpherePacking/CellInequalities/AverageMoments.lean#L43) give the barycentric identities. `surplus` denotes $\sigma(F)$ and `moment` denotes $\kappa_n(x)$. |
| Lemmas 5.7 and 5.8 | [`chord`](../SpherePacking/CellInequalities/AverageChord.lean#L34) bounds a single weight. [`transfer`](../SpherePacking/CellInequalities/AverageChord.lean#L65) and [`merge`](../SpherePacking/CellInequalities/AverageTransfer.lean#L19) justify an averaging step. |
| Theorem 5.9 | [`comparison`](../SpherePacking/CellInequalities/ScalarComparison.lean#L11) proves the inequality in [`Comparison`](../SpherePacking/CellInequalities/FlagScalar.lean#L53). [`contact_eq_zero`](../SpherePacking/CellInequalities/FourSiteSigns.lean#L18) evaluates the reference score separately. |
| Proposition 5.10 | [`nested_bound`](../SpherePacking/CellInequalities/AverageNested.lean#L87) averages over edges and then triangles. The lower bound $\chi_T$ is [`compensation`](../SpherePacking/CellInequalities/AverageTransfer.lean#L40). |

For four sites [`nested_two`](../SpherePacking/CellInequalities/AverageNested.lean#L104) applies at $x_4=2$, giving
[`signs_four`](../SpherePacking/CellInequalities/FourSiteSigns.lean#L24). For five sites the paper applies Lemma 5.2(b) to split the score exactly.
The formal proof only needs the lower bound. [`Fan.score`](../SpherePacking/CellInequalities/FanScore.lean#L42)
retains the edge credits of the incident pieces and bounds the full score
from below by the sum of the pyramid scores. The last weighted sum
is nonnegative by [`compensation_nonneg_sum`](../SpherePacking/CellInequalities/AverageTransfer.lean#L43). See
[`physical_from`](../SpherePacking/CellInequalities/FiveSiteBound.lean#L23) and [`signs_five`](../SpherePacking/CellInequalities/FiveSiteSigns.lean#L11).

## Section 6. Windows and periodic equality

* [`finiteWindow` and `finiteCentres`](../SpherePacking/Density/PackingWindow.lean#L131)
  give uniform inequalities. [`upper` and `upperCentreBound`](../SpherePacking/Density/WindowLimit.lean#L58)
  take the supremum over centers before the upper limit over radii.
* In Section 6.1, [`uniformGain`](../SpherePacking/Density/PeriodicPatch.lean#L89) and [`periodicSharp`](../SpherePacking/Density/PeriodicPatch.lean#L146)
  force equality in the local count at every center of a periodic maximizer.
  In Section 6.2, [`periodicRigidity`](../SpherePacking/Density/PeriodicRigidity.lean#L49) uses [`rigid`](../SpherePacking/Density/D4Rigidity.lean#L96)
  to identify the entire packing.
* In Section 6.3, [`IsD4.density`](../SpherePacking/Density/D4Attainment.lean#L112) and [`IsD4.centre_density`](../SpherePacking/Density/DensityAttained.lean#L64)
  give attainment. [`IsD4.delete_finite`](../SpherePacking/Theorems/FiniteDeletion.lean#L94) preserves both densities
  after any finite deletion. [`IsD4.delete_aperiodic`](../SpherePacking/Theorems/FiniteDeletion.lean#L156) rules out periodicity
  when at least one center is removed. [`one_hole`](../SpherePacking/Theorems/FiniteDeletion.lean#L195) specializes to the origin.
* [`all_balls`](../SpherePacking/Theorems/AllBalls.lean#L18) gives the open-ball bound at every positive radius,
  attainment and uniqueness under the basis-of-periods hypothesis. [`disjoint_ball_density`](../SpherePacking/Theorems/AllBalls.lean#L38)
  allows an arbitrary moving window along any radii tending to infinity.

## Section 7. Certificates for the cubic count

[`payload`](../SpherePacking/LocalCount/CountAll.lean#L12) assembles the three
quartet certificates for the cubic count. They control dispersion (`Mass`),
the marked inequality (`II`) and the harmonic upper bound (`U`).
[`Reduced.cert`](../SpherePacking/LocalCount/CountReduced.lean#L29) adds the
single-site estimate and the exterior lower bound. The
[proof guide](PROOF.md#reading-one-certificate) follows the marked inequality.

| Paper | Lean argument |
|---|---|
| 7.1. Harmonic kernels and site budget | [`zonal_pos`](../SpherePacking/LocalCount/ZonalSphere.lean#L101) proves positivity. [`countPoly`](../SpherePacking/LocalCount/Count78.lean#L49) gives the polynomial. [`leaf`](../SpherePacking/LocalCount/CountInterval.lean#L81) checks an interval by a change of variable. [`capInt_sign`](../SpherePacking/LocalCount/Count78.lean#L33) combines four such checks. [`countDiag`](../SpherePacking/LocalCount/Count78.lean#L74) gives $f(1)=6301$, so the budget is $6301/80<79$. |
| 7.2. Pair kernel, (7.1) | [`score_sum`](../SpherePacking/Spinors/SpinGram.lean#L25) gives the real inner product with the binomial factors [`dim`](../SpherePacking/Spinors/SpinNorm.lean#L19). [SpinWeights](../SpherePacking/Spinors/SpinWeights.lean) clears denominators for the reference frame. [`pass14`](../SpherePacking/Spinors/SpinPayload.lean#L110) checks the coefficient table. [`tableBlock_pos`](../SpherePacking/Spinors/SpinTable.lean#L68) and [`positive`](../SpherePacking/LocalCount/CountSpin.lean#L78) give positivity. |
| 7.3. Matching kernel | [`Valid.positive`](../SpherePacking/Pairing/CreditUnion.lean#L65) gives the nonnegative sum used for pairing in Section 8. |
| 7.4. Matrix checks | [`packed_dot`](../SpherePacking/Gram/CountGramDigits.lean#L66) recovers an integer dot product. [`psd`](../SpherePacking/Gram/CountGramSound.lean#L82) proves positive semidefiniteness by diagonal dominance of the residual. |
| 7.4. Quartets, (7.2) | [`Good.nonneg`](../SpherePacking/Quartets/PaymentPortfolio.lean#L55) combines the multipliers. [`faces_eq`](../SpherePacking/LocalCount/CountFaces.lean#L20) handles the face terms. [`target_bound`](../SpherePacking/Quartets/PaymentTarget.lean#L17) controls the residual and [`fourth_of_account`](../SpherePacking/Quartets/PaymentFourth.lean#L10) concludes the bound. |
| 7.4. Triples | [`discard_sound`](../SpherePacking/Bernstein/BernRegion.lean#L58) justifies exclusions. [`third`](../SpherePacking/Bernstein/CountQPass.lean#L109) uses bounds on the remaining boxes. |
| 7.5. Dispersion | [`bounds`](../SpherePacking/LocalCount/CountTilt.lean#L16) encloses $\sqrt8$ and [`gapNonneg`](../SpherePacking/LocalCount/CountTilt.lean#L33) controls the gap polynomial. [`dispersion`](../SpherePacking/LocalCount/CountWeighted.lean#L109) gives $Z<0.255$. |
| 7.6. Marked inequality, (7.3) | [`row`](../SpherePacking/LocalCount/CountMarked.lean#L119) combines the bounds from [`Payload.rows`](../SpherePacking/LocalCount/CountInputs.lean#L20) and [`floor`](../SpherePacking/LocalCount/PriceII.lean#L233) in [`Inputs.reduce`](../SpherePacking/LocalCount/CountReduced.lean#L47). [`sumBound`](../SpherePacking/LocalCount/Marks.lean#L80) gives the two auxiliary bounds on the marks. |
| 7.6. Allocation, (7.4) | [`jointEq`](../SpherePacking/LocalCount/CountMixedTotals.lean#L79) separates the inner sum from the two mixed sums. [`twoA`](../SpherePacking/LocalCount/CountMixedRows.lean#L73) and [`twoB`](../SpherePacking/LocalCount/CountMixedRows.lean#L84) account for both orders in each mixed sum. |
| 7.7. Harmonic upper bound | [`upper`](../SpherePacking/LocalCount/CountAngular.lean#L97) bounds the harmonic sum in terms of angular excess. |
| 7.8. Single-site estimate | [`single`](../SpherePacking/LocalCount/CountSingle.lean#L105) gives the general test. [`famZonal`, `famTest` and `famGamma`](../SpherePacking/LocalCount/Bottom.lean#L65) apply a degree-five polynomial. |
| 7.9. Exterior lower bound | [`positive`](../SpherePacking/LocalCount/CountJoint.lean#L115) combines degrees 1 through 7. [`pairCap`](../SpherePacking/LocalCount/CountExterior.lean#L86) gives cosine bounds $3/4$ and $73/100$ in two regions. [`corner0` through `corner5`](../SpherePacking/LocalCount/CountCorners.lean#L72) check the six corner polynomials. [`exterior`](../SpherePacking/LocalCount/CountExterior.lean#L207) gives $\mathcal M\ge 3.7\sum_e h_e^2$. |
| Return to Section 2.5 | [`massNorm`](../SpherePacking/LocalCount/CountBottom.lean#L137) bounds the sum of squares of the cube roots of the omitted weights in the second case. [`cubeA_sign` and `cubeB_sign`](../SpherePacking/LocalCount/Bottom.lean#L116) give the contradictions on the whole interval for $y=(\sigma/0.27803)^{1/3}$. |

## Section 8. Pairing and rigidity

Proposition 8.1 concerns the normalized configuration of Section 2.
The proof first labels the 24 inner directions, then improves the alignment
by minimizing the squared error for these labels.

| Paper | Lean argument |
|---|---|
| 8.1. Formula (8.1) | [`augmented`](../SpherePacking/Pairing/CreditUnion.lean#L28) defines $K_2,K_3,K_4$ after redistribution of the empty and singleton terms. [`mix_total` and `singleton_total`](../SpherePacking/Pairing/CreditUnion.lean#L36) regroup the sums in [`Valid.positive`](../SpherePacking/Pairing/CreditUnion.lean#L65). |
| Lemma 8.2, (8.2) and (8.3) | [`inventory`](../SpherePacking/Pairing/CreditInventory.lean#L104) and [`prices`](../SpherePacking/Pairing/CreditDispatch.lean#L28) check the 19 permutation classes. [`residual_ok`](../SpherePacking/Pairing/CreditResidual.lean#L40) and [`tolerance`](../SpherePacking/Pairing/CreditTolerance.lean#L22) control the residual. [`charged`](../SpherePacking/Pairing/CreditPremium.lean#L76) gives the $1/1600$ estimate for [`fourth_of`](../SpherePacking/Pairing/CreditBridge.lean#L23). |
| 8.2. Opposite pairs, (8.4) | [`signed_third_of`](../SpherePacking/Pairing/CreditThird.lean#L17) handles the triples. [`signed_third`, `signed_fourth` and `checked`](../SpherePacking/Pairing/CreditComplete.lean#L13) combine the checked estimates. [`Rows.credit`](../SpherePacking/Pairing/CreditSum.lean#L56) gives total credit above 22 and [`extract_pairs`](../SpherePacking/AngularRigidity/LinePairs.lean#L97) finds twelve pairs. |
| 8.3. Three cliques | [`Lines.degree`](../SpherePacking/AngularRigidity/LineRound.lean#L97) and [`Lines.small_defect`](../SpherePacking/AngularRigidity/LineResidual.lean#L105) give the degree and matrix estimates used in [`Lines.clique`](../SpherePacking/AngularRigidity/LineClique.lean#L135). |
| 8.4. Alignment | [`GoodFrame.inside` and `GoodFrame.outside`](../SpherePacking/AngularRigidity/LineAssign.lean#L39) handle the two sets of lines. [`Pairs.rounded`](../SpherePacking/AngularRigidity/LineEndpoints.lean#L42) gives squared error below $0.187$. [`matched_of_credit`](../SpherePacking/AngularRigidity/LineMatch.lean#L56) recovers all 24 labels. |
| 8.5. Lemma 8.3, (8.5) and (8.6) | [`row_positive`](../SpherePacking/AngularRigidity/PinFinite.lean#L18) gives the row inequality. [`block_ok`](../SpherePacking/AngularRigidity/PinChecks.lean#L46) checks all 576 block identities with the [`tariff`](../SpherePacking/AngularRigidity/PinRows.lean#L40) determined by inner products. The lemma [`prices_by_site`](../SpherePacking/AngularRigidity/PinPositive.lean#L70) gives nonnegativity after summation. [`stationary_zero`](../SpherePacking/AngularRigidity/PinPositive.lean#L109) handles rotations. [`indexed_bound`](../SpherePacking/AngularRigidity/PinFinite.lean#L58) gives $17/8$ for stationary tangent vectors, implying the $9/4$ estimate in [`Tangent`](../SpherePacking/AngularRigidity/PinTangent.lean#L20). |
| Proposition 8.1 | [`best.stationary`](../SpherePacking/AngularRigidity/PinAlignment.lean#L117) gives stationarity at a best alignment. [`aligned_error`](../SpherePacking/AngularRigidity/PinTangent.lean#L87) gives $y\le100\sigma^2$ for $\sigma<10^{-4}$. |

The link back to Section 2 is [`from_credit`](../SpherePacking/AngularRigidity/LineMatch.lean#L76), which uses
[`tangent_law`](../SpherePacking/AngularRigidity/PinFinite.lean#L113) and the matching from Section 8.4.

## Section 9. Evaluation of the cell scores

| Paper | Lean argument |
|---|---|
| 9.1. Formulas (9.1) and (9.2) | [`coneIntegral`](../SpherePacking/CellInequalities/LowerCap.lean#L124) and [`lineIntegral`](../SpherePacking/CellInequalities/LowerCap.lean#L111) evaluate the two integrals. |
| 9.1. Formulas (9.3) and (9.4) | [`coneIdentity`](../SpherePacking/CellInequalities/LowerIntegral.lean#L78) and [`wedgeIdentity`](../SpherePacking/CellInequalities/LowerIntegral.lean#L87) express the two bounds. The geometric arguments end at [`twoSitePositive`](../SpherePacking/CellInequalities/LowerPair.lean#L92) and [`threeSitePositive`](../SpherePacking/CellInequalities/LowerSigns.lean#L85). For a single site see [`singleSitePositive`](../SpherePacking/CellInequalities/LowerSingleton.lean#L62). |
| 9.2. Rational inequality | [`ruleSign`](../SpherePacking/CellInequalities/LowerArctan.lean#L70) and [`rationalPositive`](../SpherePacking/CellInequalities/LowerPositive.lean#L56) lead to [`twoPositive` and `threePositive`](../SpherePacking/CellInequalities/LowerCells.lean#L103). |
| 9.3. Flag fractions | [`vertex_integral` and `edge_integral`](../SpherePacking/CellInequalities/FlagPairIntegral.lean#L15) evaluate the integrals. [`vertex_eq` and `edge_eq`](../SpherePacking/CellInequalities/FlagPairCharge.lean#L16) give the angle fractions. Each contains a factor of $1/2$ before [`anglePair`](../SpherePacking/CellInequalities/FlagPairProof.lean#L11) combines the contributions. |
| 9.4. Dihedral angles | [`vertex_sum` and `edge_sum`](../SpherePacking/Geometry/GramAngles.lean#L48) give the two counting identities. [`gram_vertex` and `gram_edge`](../SpherePacking/Geometry/Dihedral.lean#L94) express the fractions in terms of dihedral angles. |
| 9.4. Regular contact | [RegularGram](../SpherePacking/CellInequalities/RegularGram.lean) evaluates the angles. [`angular_eq`](../SpherePacking/CellInequalities/RegularAngles.lean#L71) and [`Contact.formula`](../SpherePacking/CellInequalities/RegularFlag.lean#L18) give the contact score. [`contact_eq_zero_of_fan`](../SpherePacking/CellInequalities/RegularFlag.lean#L94) transfers it to the reference flag. |
| 9.5. Angular average and Lemma 9.1 | [`K`](../SpherePacking/CellInequalities/ScalarKernel.lean#L17) is the integrand in [`score_mean`](../SpherePacking/CellInequalities/ScalarScore.lean#L94). [`q_bounds`](../SpherePacking/CellInequalities/ScalarScore.lean#L18) gives its range of arguments. [`main_bound`](../SpherePacking/CellInequalities/ScalarMain.lean#L20) uses the three constraints on successive radii. |
| Lemma 9.2 | [`edge_comparison`](../SpherePacking/CellInequalities/StretchComparison.lean#L52) compares $K(s,q)$ with $K(0,q)$ at fixed $q$. |
| Lemma 9.3 | [`error_bound`](../SpherePacking/CellInequalities/ContactComparison.lean#L22) gives the Lipschitz constant $1/1250$ for $K(0,q)-P_9(q)$. [`contact_comparison`](../SpherePacking/CellInequalities/ContactComparison.lean#L36) applies this bound. |
| Formula (9.5) | [`integral_moment`](../SpherePacking/CellInequalities/ScalarMoments.lean#L32) and [`mean_pow_mix`](../SpherePacking/CellInequalities/ScalarAverages.lean#L67) compute the moments. [`mean_correction` and `errorMix_bound`](../SpherePacking/CellInequalities/ScalarIntegrate.lean#L82) handle the polynomial correction and the error. |
| Formula (9.6) and Theorem 5.9 | [`main_eq` and `main_sign`](../SpherePacking/CellInequalities/ScalarMainSign.lean#L63) give the identity and sign used in [`main_bound`](../SpherePacking/CellInequalities/ScalarMain.lean#L20). [`angular_lower`, `score_lower` and `comparison_of`](../SpherePacking/CellInequalities/ScalarAssembly.lean#L11) integrate the estimates and finish the comparison. |

### Section 9.6. Polynomial data and sign checks

[PolyTables](../SpherePacking/CellInequalities/PolyTables.lean) stores the integer
coefficients of $B_5,B_8,W_5,P_9$ and $G_0,\ldots,G_4$ in ascending powers,
with common denominator $10^9$. [PolyCore](../SpherePacking/CellInequalities/PolyCore.lean)
defines `L` and `U` for $\Lambda$ and $\Upsilon$, `priceA`, `priceB` and
`priceC` for the three prices, and `c0` through `c5` and `d0` through `d5`
for the power and Bernstein coefficients. [`pi_limits`](../SpherePacking/CellInequalities/PiBounds.lean#L10)
uses the 20-digit bounds on $\pi$ from Mathlib.

| Domain | Checked polynomials | From coefficients to signs |
|---|---|---|
| Intervals | [PolyUniSigns](../SpherePacking/CellInequalities/PolyUniSigns.lean) proves the bounds for $B_5,B_8,W_5$ and nonnegativity of $Q_0$ and $Q_1$ (`nonnegH0`, `nonnegH1`). | [`Piece.nonneg`](../SpherePacking/CellInequalities/PolyUniSound.lean#L76) |
| Rectangles | [`nonnegG`](../SpherePacking/CellInequalities/PolyBiSigns.lean#L16) proves the sign of $G$ and [`nonnegEdge`](../SpherePacking/CellInequalities/PolyBiSigns.lean#L20) the sign of $Q_{\mathrm e}$. | [`G_bern`](../SpherePacking/CellInequalities/PolyLow.lean#L105) uses degree four in each variable. [`Rect.nonneg`](../SpherePacking/CellInequalities/PolyBiSound.lean#L33) handles the ten rectangles for $Q_{\mathrm e}$. |
| Unit cube | [`all_coeffs`](../SpherePacking/CellInequalities/PolyCubeSigns.lean#L20) checks $d_0,\ldots,d_5,\Lambda,\Upsilon$. | [`Block.nonneg`](../SpherePacking/CellInequalities/PolyCubeSound.lean#L17) handles the six $d_i$. [`L_bern` and `U_bern`](../SpherePacking/CellInequalities/PolyLow.lean#L15) give the degree-three forms for $\Lambda(m,t,r)$ and $\Upsilon(t,r)$. |

Count the coefficients in Table 3 by the variables each polynomial uses.
The [30 interval pieces](../SpherePacking/CellInequalities/PolyUniData.lean)
contain 403 coefficients. The ten rectangles for $Q_{\mathrm e}$, the
single rectangle for $G$ and the square for $\Upsilon$ give
$10\cdot17^2+5^2+4^2=2931$ coefficients in two variables.
The six $d_i$ and $\Lambda$ give $6\cdot17^3+4^3=29542$ in three variables.

## Section 10. Verification

[KernelScope](../SpherePacking/Theorems/KernelScope.lean) states the unrestricted
upper bound in full and prints axiom dependencies. For the complete procedure,
see [how to check the proof](../README.md#how-to-check-it) and the
[verification guide](VERIFYING.md). The checks include
[replaying the local declarations](../scripts/audit/ReplayLocal.lean)
and [comparing theorem types and definitions](../scripts/type-audit/Inspect.lean) with a
[separate specification](../scripts/type-audit/Specification.lean).
