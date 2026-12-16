import BernProof
import BernPackProof

/-! Transfer an adaptive bound from a narrow word to the original
wide Bernstein coefficients. No upper bound on the discarded bits
is needed because the lower approximation rounds toward minus infinity. -/
namespace D4.BernBlock
open Six.Box

theorem wide_lower {b w : ℕ} (hw : w ≤ b) (q : ℕ) (a : Axis)
    {t u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    2^(b-w) * total w (narrow b w q) a t u v ≤ total b q a t u v := by
  unfold total
  rw [← Six.Box.mul]
  refine mono ht ht' fun i hi => ?_
  rw [← Six.Box.mul]
  refine mono hu hu' fun j hj => ?_
  rw [← Six.Box.mul]
  refine mono hv hv' fun k hk => ?_
  have le := a.index_lt (show i < 17 by omega) (show j < 17 by omega) (show k < 17 by omega)
  simp only [coeff,atLane,narrow_digit hw q _ le,mul_sub,← pow_add, Nat.sub_add_cancel hw]
  exact sub_le_sub (by exact_mod_cast Nat.mul_div_le (digit b q (a.index i j k)) (2^(b-w))) le_rfl

theorem widen {b w q d : ℕ} {a : Axis} {I J K : Edge} (h : w ≤ b)
    (ok : Valid w a d I J K (narrow b w q)) : Valid b a d I J K q := by
  intro x y z t u v g hx hy hz
  exact (mul_nonneg (by positivity) (ok g hx hy hz)).trans
    (wide_lower h q a hx.lower hx.upper hy.lower hy.upper hz.lower hz.upper)

#print axioms widen
end D4.BernBlock
