import PaymentTarget
import PaymentAffine

namespace D4.Seed
variable {w W b d N D C : ℕ} {z q : ℤ} {V : ℝ} {xs : List ℝ}

theorem Rep.restore (h : Rep w xs d b z ((D:ℝ)*V)) (unit : C*D=N) :
    Rep w xs d (C*b) ((C:ℤ)*z) ((N:ℝ)*V) := by
  rw [←unit,Nat.cast_mul,mul_assoc]
  exact h.mulNat _

theorem Rep.restoreWide (h : Rep w xs d b z ((D:ℝ)*V))
    (len : xs.length=6) (fit : Fits w b)
    (ok : Unsigned.widen w W b 6 d z = q) (unit : C*D=N) :
    Rep W xs d (C*b) ((C:ℤ)*q) ((N:ℝ)*V) := by
  have t := Unsigned.widen_rep h fit W
  rw [len,ok] at t
  exact t.restore unit

theorem Rep.debit (h : Rep w xs d b z ((6*2^192:ℝ)*V))
    (len : xs.length=6) (fit : Fits w b)
    (ok : Unsigned.widen w W b 6 d z = q) (unit : C*(6*2^192)=N) :
    Rep W xs d (C*b) ((-(C:ℤ))*q) ((N:ℝ)*(-V)) := by
  have t := Unsigned.widen_rep h fit W
  rw [len,ok] at t
  have u := t.scale (-(C:ℤ))
  rw [Int.natAbs_neg,Int.natAbs_natCast,Int.cast_neg,Int.cast_natCast] at u
  rw [←unit]
  push_cast
  convert u using 1
  ring

theorem Rep.three {p q r : ℤ} {X Y Z : ℝ} {e f : ℕ}
    (h : Rep W xs d b p ((N:ℝ)*X))
    (g : Rep W xs d e q ((N:ℝ)*(-Y)))
    (a : Rep W xs d f r ((N:ℝ)*Z))
    (eq : p+q+r=z) :
    Rep W xs d (b+e+f) z ((N:ℝ)*(X-Y+Z)) := by
  rw [sub_eq_add_neg,mul_add,mul_add]
  exact ((h.add g).add a).eq_word eq

#print axioms Rep.restoreWide
#print axioms Rep.debit
#print axioms Rep.three
end D4.Seed
