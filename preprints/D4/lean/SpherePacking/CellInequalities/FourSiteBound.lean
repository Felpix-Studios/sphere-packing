import FlagPairProof
import AverageNested

/-! Four sites. If the score of a strict pyramid is its volume times the
nested flag average (`FanFour`), then the scalar comparison gives a
nonnegative score for every legal four-site cell (`physical_four_of_fan`).
No ordering or strict separation of the base is needed.
Paper: the proof for four and five sites, `signs:proof`.
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real
open scoped Classical

/-- Only the specialization of the common fan to squared apex distance 2
is used in this step. -/
def FanFour : Prop := ∀ {S : Finset E} (C : Flag.Chain S) {Z : E}, Z ∈ normal S →
  pyramid S Z = volume.real (positive S {Z}) * nested C 2

theorem physical_four_of_fan (fan : FanFour) (cmp : Comparison) (ct : 0 ≤ contact)
    {S : Finset E} (n : S.card = 4) (pack : Separated S) (h : legal S S) :
    0 ≤ fullScore S := by
  obtain ⟨C⟩ := Flag.chain_of h pack n
  obtain ⟨Z,hZ⟩ := four_normal_exists h pack n
  rw [four_double h pack n hZ,fan C hZ]
  exact mul_nonneg (by norm_num) (mul_nonneg measureReal_nonneg (nested_two C cmp ct))

#print axioms physical_four_of_fan
end D4.Cell.Flag
