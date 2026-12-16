import SpherePacking4
import PackingConventions
import FiniteDeletion

/-!
# The open-ball version of the four-dimensional packing theorem

Use disjoint open balls of any common positive radius. The supremum
over packing sets is attained even if every window is centred at zero.
The statement includes both the finite bound and periodic rigidity.
Paper: deleting centers and open balls, `window:attainment`.
-/
noncomputable section
namespace SpherePacking4
open MeasureTheory Metric Filter Real
open scoped Classical Pointwise

theorem all_balls :
    (∀ a : ℝ, 0 < a →
      IsGreatest (fixedDensity a '' {X : Set Space | OpenPacking a X}) (π^2/16) ∧
      (OpenPacking a (a • lattice) ∧ fixedDensity a (a • lattice) = π^2/16) ∧
      (∀ X : Set Space, OpenPacking a X →
        (∀ y : Space, ∀ t : ℝ, 0 < t →
          openFraction a X y t ≤ π^2/16 * (1 + a*(1+√2)/t)^4) ∧
        fixedDensity a X ≤ π^2/16 ∧
        (BasisPeriods X → (fixedDensity a X = π^2/16 ↔ Copy (a⁻¹ • X))))) ∧
    (Packing (lattice \ {0}) ∧ density (lattice \ {0}) = π^2/16 ∧
      centreDensity (lattice \ {0}) = 1/8 ∧
      ¬ Periodic (lattice \ {0}) ∧ ¬ Copy (lattice \ {0})) := by
  refine ⟨?_, one_hole⟩
  intro a ha
  refine ⟨greatest_open sphere_packing ha, lattice_open ha, ?_⟩
  intro X h
  exact ⟨fun y _ ht => finite_open sphere_packing ha h y ht,
    fixed_open sphere_packing ha h⟩

/-- No normalization or project predicate in the assertion. -/
theorem disjoint_ball_density (a : ℝ) (ha : 0 < a)
    (X : Set (EuclideanSpace ℝ (Fin 4))) (h : X.PairwiseDisjoint fun x => ball x a)
    {ι : Type*} {f : Filter ι} [NeBot f] {r : ι → ℝ} (hr : Tendsto r f atTop)
    (y : ι → EuclideanSpace ℝ (Fin 4)) :
    limsup (fun i =>
      volume.real (ball (y i) (r i) ∩ ⋃ x ∈ X, ball x a) /
      volume.real (ball (y i) (r i))) f ≤ π^2/16 :=
  (moving_open sphere_packing ha h hr y).1

#print axioms all_balls
end SpherePacking4
