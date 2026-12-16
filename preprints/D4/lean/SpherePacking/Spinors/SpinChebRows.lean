import SpinBuckets
import CountFloor

/-!
# Exact power and first-kind Chebyshev rows

A row represents one power of an affine coordinate. Coefficients are
integers and use a common scale chosen by the caller. The two rules
support ordinary powers for a coordinate change, or Chebyshev powers
for a bound by the sum of the absolute coefficients.
-/

namespace D4.Six.Cheb
open Short

inductive Basis where
  | power
  | cheb

noncomputable section

def multiplier : Basis → ℝ → ℝ
  | .power, x => x
  | .cheb, x => 2*x

theorem invariant (x : ℝ) (i : ℕ) :
    ∃ s : ℝ, T i x ^ 2 + (1-x^2)*s^2 = 1 ∧
      T (i+1) x = x*T i x - (1-x^2)*s := by
  induction i with
  | zero => exact ⟨0,by simp [T_zero],by simp [T_one,T_zero]⟩
  | succ i ih =>
    obtain ⟨s,h,k⟩ := ih
    refine ⟨T i x + x*s,?_,?_⟩
    · rw [k]
      linear_combination h
    · rw [T_step,k]
      ring

theorem cheb_bound {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (i : ℕ) : |T i x| ≤ 1 := by
  obtain ⟨s,h,_⟩ := invariant x i
  have k : 0 ≤ 1-x^2 := by nlinarith only [hx.1,hx.2]
  have z : T i x ^ 2 ≤ 1 := by linarith only [h,mul_nonneg k (sq_nonneg s)]
  exact abs_le.mpr ⟨by nlinarith only [z],by nlinarith only [z]⟩

theorem update (x : ℝ) (i : ℕ) :
    T (i+1) x + T (if i=0 then 1 else i-1) x = 2*x*T i x := by
  cases i with
  | zero => simp [T_zero,T_one]; ring
  | succ i => simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,T_step]; ring

#print axioms cheb_bound
end
end D4.Six.Cheb
