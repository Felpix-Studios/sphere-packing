import CountColumns
import CountRadialData
import CornerSOSOpp0
import CornerSOSOpp1

/-! Nonnegative opposite-edge multipliers for the exact mass bound.
The same two squares are used for all corners. The cyclic argument
reduces all eight bit triples to four checks, including boundaries. -/
noncomputable section
namespace D4.Formula.Corners
open Credit.Triple Credit.Triple.Squares Radial

def multiplier : Bool → Squares.Packed
  | false => CornerOpp0.s0
  | true => CornerOpp1.s0

theorem checked : ∀ i, (multiplier i).Nonnegative := by
  intro i
  cases i
  · exact CornerOpp0.s0_nonneg
  · exact CornerOpp1.s0_nonneg

def extra (x y z : ℝ) (i : Bool) : ℝ := (multiplier i).value z x y

theorem paid (x y z : ℝ) (i : Bool) : 0 ≤ extra x y z i :=
  checked i z x y

def bill (i j k : Bool) (x y z : ℝ) :=
  Bits.trial (offer.anchor x y z (extra x y z)) i j k

def value (x y z : ℝ) (i j k : Bool) :=
  bill i j k x y z + bill j k i z x y + bill k i j y z x +
    22 * (21 + Bits.flag i + Bits.flag j + Bits.flag k) *
      D4.Tuple.mean (face Data.faceMass) x y z

def Bound (i k : Bool) : Prop :=
  ∀ x y z, Block.triangle (3/4) (3/4) x y z → value x y z i i k ≤ Costs.m4

theorem cyclic (x y z : ℝ) (i j k : Bool) :
    value x y z i j k = value z x y j k i := by
  unfold value D4.Tuple.mean
  ring

theorem transfer (rows : ∀ i k, Bound i k) : offer.Triple (face Data.faceMass) := by
  intro x y z h
  refine ⟨extra x y z,extra z x y,extra y z x,paid _ _ _,paid _ _ _,paid _ _ _,?_⟩
  intro i j k
  change value x y z i j k ≤ Costs.m4
  by_cases h₁ : i = j
  · subst j
    exact rows i k _ _ _ h
  rw [cyclic]
  by_cases h₂ : j = k
  · subst k
    exact rows j i _ _ _ (turn (turn h))
  have h₃ : k = i := by cases i <;> cases j <;> cases k <;> simp_all
  subst k
  rw [cyclic]
  exact rows i j _ _ _ (turn h)

#print axioms checked
#print axioms paid
#print axioms transfer
end D4.Formula.Corners
