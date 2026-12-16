import CountRational
import SpinChebRows

/-!
# Absolute bounds for unequal closed coordinate intervals

Each of six axes may use its own two signed numerators. The denominator
is common across all coordinates. Degenerate endpoints are allowed.
-/

namespace D4.Six.Cheb

structure Axis where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

namespace Axis

def l (a : Axis) : ℤ := 2*(a.lo+a.hi)
def r (a : Axis) : ℤ := a.hi-a.lo

noncomputable section
variable {a : Axis} {d : ℕ} {x : ℝ}

def coords (a : Axis) (d : ℕ) (x : ℝ) : ℝ :=
  if a.hi = a.lo then 0 else (2*d*x-a.lo-a.hi) / ((a.hi:ℝ)-a.lo)

def inRange (a : Axis) (d : ℕ) (x : ℝ) := (a.lo:ℝ)/d ≤ x ∧ x ≤ (a.hi:ℝ)/d

theorem limits (h : a.inRange d x) (hd : 0 < d) :
    (a.lo:ℝ) ≤ d*x ∧ (d:ℝ)*x ≤ a.hi := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [mul_comm]
  exact ⟨(div_le_iff₀ dp).mp h.1,(le_div_iff₀ dp).mp h.2⟩

theorem range (h : a.inRange d x) (hd : 0 < d) :
    a.coords d x ∈ Set.Icc (-1) 1 := by
  obtain ⟨lo,hi⟩ := limits h hd
  rw [coords]
  split
  · exact ⟨by norm_num,by norm_num⟩
  · rename_i hn
    have p : (a.lo:ℝ) < a.hi :=
      lt_of_le_of_ne (lo.trans hi) (by exact_mod_cast (Ne.symm hn))
    refine ⟨(le_div_iff₀ (sub_pos.mpr p)).mpr ?_,(div_le_iff₀ (sub_pos.mpr p)).mpr ?_⟩ <;>
      linarith only [lo,hi]

theorem affine (h : a.inRange d x) (hd : 0 < d) :
    (a.l:ℝ) + a.r * multiplier .cheb (a.coords d x) = ((4*d:ℕ):ℝ)*x := by
  obtain ⟨lo,hi⟩ := limits h hd
  simp only [l,r,multiplier,coords,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    Nat.cast_mul,Nat.cast_ofNat]
  split
  · rename_i e
    rw [e] at hi ⊢
    linarith only [lo,hi]
  · rename_i hn
    have p : (a.hi:ℝ)-a.lo ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    field_simp
    ring
end
end Axis

namespace Rect

noncomputable section
variable {a : Rect} {d m n : ℕ} {x y z u v w : ℝ} {p : Frac}

end
end Rect
end D4.Six.Cheb
