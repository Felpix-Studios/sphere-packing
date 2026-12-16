import SpherePacking4
import OpenStatement
import FiniteEstimate

/-! Check the public statement and its upper bound in expanded form.
Paper: the main theorem `thm:main`; see `verify:statement`. -/
namespace SpherePacking4
open MeasureTheory Metric Filter Real

example : Statement := sphere_packing

example (X : Set (EuclideanSpace ℝ (Fin 4)))
    (h : X.Pairwise fun x y => 2 ≤ dist x y) :
    limsup (fun t : ℝ => ⨆ y : EuclideanSpace ℝ (Fin 4),
      volume.real (closedBall y t ∩ ⋃ x ∈ X, closedBall x 1) /
        volume.real (closedBall y t)) atTop ≤ π ^ 2 / 16 := upper_bound X h

#print axioms sphere_packing
#print axioms upper_bound
#print axioms all_balls
#print axioms disjoint_ball_density
#print axioms finite_volume
#print axioms D4.Global.count_checked
#print axioms D4.Global.pairing_checked
#print axioms D4.Cell.cell_signs
end SpherePacking4
