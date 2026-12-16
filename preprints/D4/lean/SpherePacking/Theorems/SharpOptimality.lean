import CountPhysical
import CellSigns

/-! The complete cell signs, the sharp count and the matching law
supply all three inputs of the finite-window and density theorem.
Paper: the main theorem `thm:main`; see `verify:statement`.
-/
noncomputable section
namespace D4.Global
open D4.Window4
open D4.Rigidity (IsD4 scaledD4)
open Real
open scoped Classical

theorem sharp_optimality :
    (∀ X : Set E, Packing X →
      (∀ y : E, ∀ t : ℝ, 0 < t →
        fraction X y t ≤ π ^ 2 / 16 * (1 + (1 + √2) / t) ^ 4) ∧
      upperDensity X ≤ π ^ 2 / 16 ∧ upperCentres X ≤ 1 / 8 ∧
      (Periodic X → (upperDensity X = π ^ 2 / 16 ↔ IsD4 X) ∧
        (upperCentres X = 1 / 8 ↔ IsD4 X))) ∧
    IsGreatest densities (π^2 / 16) ∧ IsGreatest centreDensities (1 / 8) ∧
    Packing scaledD4 ∧ Periodic scaledD4 ∧
      upperDensity scaledD4 = π^2 / 16 ∧ upperCentres scaledD4 = 1 / 8 :=
  assembly Cell.cell_signs count_checked pairing_checked

#print axioms sharp_optimality
end D4.Global
