import CountSeedRep

namespace D4.Seed

variable {w b c d : ℕ} {p q z : ℤ} {a h u v x : ℝ} {xs : List ℝ}

def Fits (w b : ℕ) : Prop := 2*b < 2^w
instance (w b : ℕ) : Decidable (Fits w b) := inferInstanceAs (Decidable (2*b < 2^w))

lemma Rep.bound (hr : Rep w xs d b z u) :
    |z| * ((2:ℤ)^w-1) ≤ (b:ℤ) * (2^(bits w xs.length d)-1) := by
  have nonneg (t : ℕ) : 0 ≤ (2:ℤ)^t-1 :=
    sub_nonneg.mpr (one_le_pow₀ (by decide))
  induction hr with
  | @nil d b z hz =>
    have h : |z| ≤ (b:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hz
    simpa [slots,bits] using mul_le_mul_of_nonneg_right h (nonneg w)
  | @zero x xs b z hz =>
    have h : |z| ≤ (b:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hz
    simpa [slots,bits] using mul_le_mul_of_nonneg_right h (nonneg w)
  | @step x xs d b p q a h _ _ hp hq =>
    simp only [List.length_cons] at hp ⊢
    rw [join_eq,bits_succ,pow_add]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (nonneg w)).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^bits w (xs.length+1) d),add_mul]
    nlinarith only [hp, mul_le_mul_of_nonneg_left hq
      (by positivity : (0:ℤ) ≤ 2^bits w (xs.length+1) d)]

lemma Rep.small (hr : Rep w xs d b z u) (hw : 0 < w) (hf : Fits w b) :
    2*|z| < (2:ℤ)^(bits w xs.length d) := by
  have hs : 2*(b:ℤ) ≤ (2:ℤ)^w-1 := by
    have h : 2*(b:ℤ) < (2:ℤ)^w := by exact_mod_cast (show 2*b < 2^w from hf)
    omega
  have hpos : 0 < (2:ℤ)^w-1 := sub_pos.mpr (one_lt_pow₀ (by decide) hw.ne')
  have hi : 0 ≤ (2:ℤ)^(bits w xs.length d)-1 :=
    sub_nonneg.mpr (one_le_pow₀ (by decide))
  apply lt_of_mul_lt_mul_right _ hpos.le
  nlinarith only [hr.bound, mul_le_mul_of_nonneg_right hs hi,hpos]

theorem high_join {k : ℕ} (h : 2*|p| < (2:ℤ)^k) :
    high k (join k p q) = q := by
  change (join k p q + join k p q + ((1 <<< k : ℕ):ℤ)) >>> (k+1) = q
  rw [join_eq,Int.shiftRight_eq_div_pow,Nat.shiftLeft_eq,pow_succ]
  push_cast
  have hlo := neg_le_abs p
  have hhi := le_abs_self p
  apply le_antisymm
  · rw [Int.le_iff_lt_add_one, Int.ediv_lt_iff_lt_mul (by positivity)]
    nlinarith
  · rw [Int.le_ediv_iff_mul_le (by positivity)]
    nlinarith

theorem low_join {k : ℕ} (h : 2*|p| < (2:ℤ)^k) :
    low k (join k p q) = p := by
  change join k p q - (high k (join k p q) <<< k) = p
  rw [high_join h, join_eq,Int.shiftLeft_eq]
  ring

theorem Rep.unique (hu : Rep w xs d b z u) (hv : Rep w xs d c z v)
    (hw : 0 < w) (hb : Fits w b) (hc : Fits w c) : u = v := by
  generalize hy : z = y at hv
  induction hu generalizing y v with
  | nil hz =>
    cases hv with
    | nil => rw [hy]
  | zero hz =>
    cases hv with
    | zero => rw [hy]
  | @step x xs d b p q a h A B ip iq =>
    cases hv with
    | @step _ _ _ _ r s _ _ C D =>
      have eq := congrArg (high (bits w (xs.length+1) d)) hy
      have eq' := congrArg (low (bits w (xs.length+1) d)) hy
      have ha := A.small hw hb
      have hr := C.small hw hc
      simp only [List.length_cons] at ha hr
      rw [high_join ha,high_join hr] at eq
      rw [low_join ha,low_join hr] at eq'
      rw [ip hb _ eq' C,iq hb _ eq D]

#print axioms Rep.unique
end D4.Seed
