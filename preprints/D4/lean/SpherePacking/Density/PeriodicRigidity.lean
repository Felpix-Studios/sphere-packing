import PeriodicPatch
import D4Rigidity

/-!
# Periodic rigidity from finite data only

A finite-patch equality statement suffices for an infinite periodic packing.
All translates of a centre have the same positive support up to translation.
The only geometric and numerical premises are named in `localToGlobal`.
Paper: propagation, `window:propagation`.
-/

noncomputable section
namespace D4
namespace Window4
open MeasureTheory Metric Filter Real

/-- The needed finite local statement, with equality expressed as a contact shell. -/
def LocalSharp : Prop :=
  ∀ s : Finset E, Packing (s : Set E) → ∀ p ∈ s, Physical.count s p ≤ 24 ∧
    (Physical.count s p = 24 → ∃ F : Rigidity.Frame,
      ∀ v, ‖v‖ = 2 → (p + F v ∈ s ↔ v ∈ Rigidity.scaledD4))

theorem cubicOfSharp (sharp : LocalSharp) : CubicBound :=
  fun s hs p hp => (sharp s hs p hp).1

theorem emptyDensity : upperDensity ∅ = 0 := by
  simp [upperDensity, fraction, covered, region, limsup_const]

theorem emptyCentres : upperCentres ∅ = 0 := by
  simp [upperCentres, centreRatio, count, limsup_const]

theorem nonemptyOfSharp {X : Set E}
    (eq : π ^ 2 / 16 ≤ upperDensity X ∨ 1 / 8 ≤ upperCentres X) :
    X.Nonempty := by
  by_contra e
  rw [Set.not_nonempty_iff_eq_empty.mp e, emptyDensity, emptyCentres] at eq
  exact eq.elim (not_le.mpr (by positivity)) (not_le.mpr (by norm_num))

theorem shellAt {X : Set E} (h : Packing X) (loc : LocalSharp) {p : E} (hp : p ∈ X)
    (eq : star h p = 24) :
    ∃ F : Rigidity.Frame, ∀ v, ‖v‖ = 2 → (p + F v ∈ X ↔ v ∈ Rigidity.scaledD4) := by
  obtain ⟨F, shell⟩ := (loc _ (patchPacking h p R) p (patchCentre h hp)).2 eq
  refine ⟨F, fun v hv => ?_⟩
  have dist2 : dist (p + F v) p = 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, F.norm_map, hv]
  rw [← shell v hv, memPatch, dist2, and_iff_left (by linarith only [radLow] : (2 : ℝ) ≤ R)]

theorem periodicRigidity (cells : FiniteDeficit) (loc : LocalSharp) {X : Set E}
    (h : Packing X) (per : Periodic X)
    (eq : π ^ 2 / 16 ≤ upperDensity X ∨ 1 / 8 ≤ upperCentres X) :
    ∃ p ∈ X, ∃ F : Rigidity.Frame, X = (fun v => p + F v) '' Rigidity.scaledD4 := by
  have stars := periodicSharp h cells (cubicOfSharp loc) per eq
  exact Rigidity.rigid (nonemptyOfSharp eq) h fun p hp => shellAt h loc hp (stars p hp)

/-- The translation supremum controls the usual fixed-origin upper density
and any choice of centres along a sequence of windows. -/
theorem movingLeUpper (X : Set E) {ι : Type*} {f : Filter ι} [NeBot f]
    {r : ι → ℝ} (hr : Tendsto r f atTop) (y : ι → E) :
    limsup (fun i => fraction X (y i) (r i)) f ≤ upperDensity X := by
  let u := fun t : ℝ => ⨆ z : E, fraction X z t
  have nn (t : ℝ) : 0 ≤ u t := (fractionNonneg X 0 t).trans (fractionLeSup X 0 t)
  have b : IsBoundedUnder (· ≤ ·) f (u ∘ r) := hr.isBoundedUnder_comp (supBound X)
  refine le_trans ?_ (hr.limsup_comp_le_limsup
    (isCoboundedUnder_le_of_le (map r f) nn) (supBound X))
  exact limsup_le_limsup (Eventually.of_forall fun i => fractionLeSup X (y i) (r i))
    (isCoboundedUnder_le_of_le f fun i => fractionNonneg X (y i) (r i)) b

/-- The complete transfer from the finite account and the finite local theorem.
There is no periodic quotient or infinite-packing geometric premise here. -/
theorem localToGlobal (cells : SignedAccounts) (loc : LocalSharp)
    (X : Set E) (h : Packing X) :
    (∀ y : E, ∀ t : ℝ, 0 < t →
      fraction X y t ≤ π ^ 2 / 16 * (1 + (1 + √2) / t) ^ 4) ∧
    upperDensity X ≤ π ^ 2 / 16 ∧ upperCentres X ≤ 1 / 8 ∧
    (Periodic X → (π ^ 2 / 16 ≤ upperDensity X ∨ 1 / 8 ≤ upperCentres X) →
      ∃ p ∈ X, ∃ F : Rigidity.Frame, X = (fun v => p + F v) '' Rigidity.scaledD4) := by
  have defic := deficitOfAccounts cells
  have enlarged := enlargementOfDeficit defic (cubicOfSharp loc)
  exact ⟨fun y _ ht => finiteWindow enlarged h y ht, upper enlarged h,
    upperCentreBound enlarged h, periodicRigidity defic loc h⟩

#print axioms cubicOfSharp
#print axioms emptyDensity
#print axioms emptyCentres
#print axioms nonemptyOfSharp
#print axioms shellAt
#print axioms periodicRigidity
#print axioms movingLeUpper
#print axioms localToGlobal

end Window4
end D4
