import CreditSymmetric
import CreditWeights

/-! # One nonnegative quartet multiplier
A block supplies a polynomial S that is nonnegative for all real inputs.
Symmetrize it over the four labels, then apply a physical weight. -/
namespace D4.S4
open Six Six.Frac D4.Tuple

def part (kind : Kind) (c d : ℕ) (S : Frac) : Frac :=
  multiply (kind.weight c d) (sym4 S)

noncomputable section

theorem sym4_pos {S : Frac}
    (hs : ∀ x y z u v w, 0 ≤ atR x y z u v w S) (x y z u v w : ℝ) :
    0 ≤ atR x y z u v w (sym4 S) := by
  have h₂ (a b c d e f : ℝ) : 0 ≤ atR a b c d e f (avg2 S) := by
    rw [avg2_eq]
    exact div_nonneg (add_nonneg (hs _ _ _ _ _ _) (hs _ _ _ _ _ _)) (by norm_num)
  have h₃ (a b c d e f : ℝ) : 0 ≤ atR a b c d e f (avg3 S) := by
    rw [avg3_eq]
    exact div_nonneg (add_nonneg (add_nonneg (h₂ _ _ _ _ _ _) (h₂ _ _ _ _ _ _))
      (h₂ _ _ _ _ _ _)) (by norm_num)
  rw [sym4_eq]
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (h₃ _ _ _ _ _ _) (h₃ _ _ _ _ _ _))
    (h₃ _ _ _ _ _ _)) (h₃ _ _ _ _ _ _)) (by norm_num)

theorem part_pos {kind : Kind} {c d : ℕ} {x y z u v w : ℝ} {S : Frac}
    (hs : ∀ x y z u v w, 0 ≤ atR x y z u v w S) (hd : 0 < d)
    (h : Shape ((c:ℝ)/d) x y z u v w) :
    0 ≤ atR x y z u v w (part kind c d S) := by
  rw [part,multiply_eq]
  exact mul_nonneg (kind.pos _ _ _ _ _ _ hd h) (sym4_pos hs _ _ _ _ _ _)

#print axioms sym4_pos
#print axioms part_pos
end
end D4.S4
