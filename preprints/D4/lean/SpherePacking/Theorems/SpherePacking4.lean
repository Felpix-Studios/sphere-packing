import PackingTheorem4
import SharpOptimality

/-!
# Public theorem names for dimension four
The main theorem `thm:main` and its upper bound, under the names that the
root module `SpherePacking` uses.
Paper: `thm:main` and `verify:statement`.
-/

namespace SpherePacking4
open MeasureTheory Metric Filter Real

/-- The four-dimensional sphere packing theorem with a finite-window bound,
attainment and classification of periodic maximizers. -/
theorem sphere_packing : Statement := D4.Global.sharp_optimality

/-- The upper bound alone, written without any project-specific predicates. -/
theorem upper_bound (X : Set (EuclideanSpace ℝ (Fin 4)))
    (h : X.Pairwise fun x y => 2 ≤ dist x y) :
    limsup (fun t : ℝ => ⨆ y : EuclideanSpace ℝ (Fin 4),
      volume.real (closedBall y t ∩ ⋃ x ∈ X, closedBall x 1) /
        volume.real (closedBall y t)) atTop ≤ π ^ 2 / 16 :=
  (sphere_packing.1 X h).2.1

#print axioms sphere_packing
end SpherePacking4
