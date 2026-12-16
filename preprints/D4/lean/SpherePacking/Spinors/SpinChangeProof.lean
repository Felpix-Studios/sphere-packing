import SpinPush
import SpinPackRows
import SpinLiftProof

/-! Each pass is a kernel-checkable map on signed radial words.
Linear substitution is exact for arbitrary real arguments. -/
namespace D4.Kernel.Pack
set_option maxHeartbeats 1600000
noncomputable section
variable {w b : ℕ} {u v x : ℝ} {z : ℤ}

theorem expandRow_ok (r : Rad w u v 8 8 b z x) (X Y Z : ℝ)
    (G : ℕ → ℝ) (k : ℕ → ℕ → ℕ) (i n : ℕ) (l : List ℤ)
    (len : l.length ≤ n+1)
    (hk : ∀ j d, j+d=i+n → G (k j d) = X^j * Y^d * Z) :
    Series w u v G (expandRow k z i n l) (mass l*b) (x*X^i*valueAt X Y n l*Z) := by
  induction l generalizing i n with
  | nil => simp only [valueAt,mul_zero,zero_mul]; exact .nil _
  | cons c l ih =>
    rw [expandRow,mass,add_mul,valueAt]
    have rest : Series w u v G (expandRow k z (i+1) (n-1) l) (mass l*b)
        (x*X^(i+1)*valueAt X Y (n-1) l*Z) := by
      cases n with
      | zero =>
        have h : l=[] := by simpa using len
        subst l
        simp only [valueAt,mul_zero,zero_mul]
        exact .nil _
      | succ n =>
        simp only [List.length_cons] at len
        exact ih _ _ (by omega) fun j d h => hk j d (by omega)
    have comb := Series.cons (k:=k i n) (r.scale c) rest (le_refl _)
    rw [hk i n rfl,pow_succ] at comb
    convert comb using 1 <;> first | rfl | ring

theorem rows_ok (r : Rad w u v 8 8 b z x) (X Y Z : ℝ)
    (G : ℕ → ℝ) (k : ℕ → ℕ → ℕ) (a c : ℕ) (h : a+c ≤ 14)
    (hk : ∀ j d, j+d=a+c → G (k j d) = X^j * Y^d * Z) :
    Series w u v G (expandRow k z 0 (a+c) (rows a c)) (b*2^14)
      (x*((X+Y)^a * (X-Y)^c * Z)) := by
  have e := expandRow_ok r X Y Z G k 0 (a+c) (rows a c) (rows_length _ _).le
    (by simpa using hk)
  rw [pow_zero,rows_value,mul_one] at e
  rw [← mul_assoc x]
  exact e.inc (by rw [mul_comm b]; exact Nat.mul_le_mul_right _ <|
    (rows_mass _ _).trans (Nat.pow_le_pow_right (by decide) h))

theorem left_change (w : ℕ) (u v A B C D : ℝ) :
    Preserves w u v (angular (A+B) (A-B) C D) (angular A B C D) (2^14) (changeAt false) := by
  intro k z b x h r
  let a := k/4096
  let j := k/256%16
  let c := k/16%16
  let d := k%16
  change a+j+c+d ≤ 14 at h
  have e := rows_ok r A B (C^c*D^d) (angular A B C D) (fun i n => address i n c d) a j
    (by omega) (fun i n t => by rw [angular_eq (by omega)]; ring)
  change Series _ _ _ _ _ _ (x*((A+B)^a*(A-B)^j*C^c*D^d))
  rw [mul_assoc ((A+B)^a*(A-B)^j)]
  exact e

theorem right_change (w : ℕ) (u v A B C D : ℝ) :
    Preserves w u v (angular A B (C+D) (C-D)) (angular A B C D) (2^14) (changeAt true) := by
  intro k z b x h r
  let a := k/4096
  let j := k/256%16
  let c := k/16%16
  let d := k%16
  change a+j+c+d ≤ 14 at h
  have e := rows_ok r C D (A^a*B^j) (angular A B C D) (address a j) c d
    (by omega) (fun i n t => by rw [angular_eq (by omega)]; ring)
  change Series _ _ _ _ _ _ (x*(A^a*B^j*(C+D)^c*(C-D)^d))
  rw [mul_assoc (A^a*B^j),mul_comm (A^a*B^j)]
  exact e

theorem pivot_change (w : ℕ) (u v A B C D : ℝ) :
    Preserves w u v (angular A C B D) (angular A B C D) 1 pivotAt := by
  intro k z b x h r
  have e := Series.one r (angular A B C D)
    (address (k/4096) (k/16%16) (k/256%16) (k%16))
  rw [angular_eq (by omega)] at e
  rw [Nat.mul_one]
  unfold angular
  convert e using 1 <;> first | rfl | ring

#print axioms left_change
#print axioms right_change
#print axioms pivot_change
end
end D4.Kernel.Pack
