import SpinSlots

/-! Signed extraction of an entire homogeneous block at a time. The
bound on the sum of absolute coefficients prevents hidden carries. -/
namespace D4.Spin.Digits
open Sparse

def basis (p : Rad) (u : Tag) : ℤ := 2^(p.width*u.lo p)

def zone (p : Rad) (n : ℕ) (q : Terms) : ℤ :=
  (q.map fun u => if n ≤ u.1.e.z then
      u.2 * 2^(p.width*u.1.lo p + p.z * (u.1.e.z-n)) else 0).sum

def piece (p : Rad) (n : ℕ) (q : Terms) : ℤ :=
  (q.map fun u => if u.1.e.z = n then u.2 * basis p u.1 else 0).sum

def shifted (v : List ℤ) (n k : ℕ) : ℤ :=
  if n ≤ k then (v[k-n]?).getD 0 else 0

def proj (p : Rad) (v : List ℤ) (n : ℕ) (q : Terms) : ℤ :=
  (q.map fun u => shifted v n u.1.e.z * (u.2 * basis p u.1)).sum

theorem zone_zero (p : Rad) (q : Terms) : zone p 0 q = pack p q := by
  simp [zone,pack,Tag.pos_eq]

theorem zone_split (p : Rad) (q : Terms) (n : ℕ) :
    zone p n q = piece p n q + sw p.z (zone p (n+1) q) := by
  induction q with
  | nil => simp [zone,piece,sw]
  | cons u q ih =>
    unfold zone piece sw at ih ⊢
    simp only [List.map_cons,List.sum_cons,Int.shiftLeft_eq,add_mul] at ih ⊢
    rw [ih]
    rcases lt_trichotomy u.1.e.z n with h | h | h
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      ring
    · rw [if_pos (by omega),if_pos h,if_neg (by omega)]
      simp [basis,h,add_assoc]
    · rw [if_pos (by omega),if_neg (by omega),if_pos (by omega)]
      rw [show u.1.e.z-n = (u.1.e.z-(n+1))+1 by omega,
        Nat.mul_succ,← Nat.add_assoc,pow_add _ _ p.z]
      ring

variable {p : Rad} {q : Terms}

theorem piece_bound (h : grade p.left p.right q) (n : ℕ) :
    |piece p n q| ≤ (mass q : ℤ) * 2^(p.z-p.width) := by
  induction q with
  | nil => simp [piece,mass]
  | cons u q ih =>
    have hu := (Tag.fits_lo (show fits p u.1 from h _ (by simp))).1
    specialize ih (fun v hv => h v (by simp [hv]))
    have e : p.width * u.1.lo p ≤ p.z - p.width := by
      have g := Nat.mul_le_mul_left p.width hu
      rw [Rad.z_eq]
      rw [Nat.mul_succ] at g
      omega
    have h₀ : |if u.1.e.z = n then u.2 * basis p u.1 else 0| ≤
        (u.2.natAbs:ℤ) * 2^(p.z-p.width) := by
      split
      · rw [abs_mul,Int.natCast_natAbs,abs_of_nonneg (by unfold basis; positivity : 0 ≤ basis p u.1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) e) (abs_nonneg _)
      · simp
    unfold piece mass at ih ⊢
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₀ ih)

theorem liftZ_step (p : Rad) (x y : ℤ) (k : 0 < p.z) (h : 2 * |x| < (2:ℤ)^p.z) :
    liftZ p (x + sw p.z y) = y := by
  have h₂ : (2:ℤ)^p.z = 2^(p.z-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel k]
  rw [liftZ,sw,sw,Int.shiftLeft_eq,Int.shiftLeft_eq,Int.shiftRight_eq_div_pow]
  push_cast
  apply le_antisymm
  · rw [Int.le_iff_lt_add_one,Int.ediv_lt_iff_lt_mul (by positivity)]
    nlinarith only [le_abs_self x,h,h₂]
  · rw [Int.le_ediv_iff_mul_le (by positivity)]
    nlinarith only [neg_le_abs x,h,h₂]

theorem piece_small (h : grade p.left p.right q) (hm : 2 * mass q < 2^p.width) (n : ℕ) :
    2 * |piece p n q| < (2:ℤ)^p.z := by
  have hb : (2:ℤ) * mass q < 2^p.width := by exact_mod_cast hm
  have hz : p.width ≤ p.z := by
    rw [p.z_eq]
    exact Nat.le_mul_of_pos_right _ p.cells_pos
  calc
    2 * |piece p n q| ≤ 2 * ((mass q : ℤ) * 2^(p.z-p.width)) :=
      mul_le_mul_of_nonneg_left (piece_bound h n) (by decide)
    _ < (2:ℤ)^p.width * 2^(p.z-p.width) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hb (by positivity)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hz]

theorem shifted_cons (w : ℤ) (v : List ℤ) (n k : ℕ) :
    shifted (w::v) n k = (if k=n then w else 0) + shifted v (n+1) k := by
  unfold shifted
  rcases lt_trichotomy k n with h | h | h
  · simp [show ¬ n ≤ k by omega,show ¬ n+1 ≤ k by omega,h.ne]
  · simp [h]
  · rw [if_pos (by omega),if_neg h.ne',if_pos (by omega),
         show k-n = (k-(n+1))+1 by omega]
    simp

theorem proj_cons (p : Rad) (w : ℤ) (v : List ℤ) (n : ℕ) (q : Terms) :
    proj p (w::v) n q = w * piece p n q + proj p v (n+1) q := by
  induction q with
  | nil => simp [proj,piece]
  | cons u q ih =>
    unfold proj piece at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    rw [ih,shifted_cons]
    split <;> ring

theorem applyZ_zone (h : grade p.left p.right q) (hm : 2 * mass q < 2^p.width)
    (hw : 0 < p.width) (v : List ℤ) (n : ℕ) :
    applyZ p v (zone p n q) = proj p v n q := by
  induction v generalizing n with
  | nil => simp [applyZ,proj,shifted]
  | cons w v ih =>
    have hz : 0 < p.z := by rw [p.z_eq]; exact Nat.mul_pos hw p.cells_pos
    rw [applyZ,zone_split,liftZ_step _ _ _ hz (piece_small h hm n)]
    rw [add_sub_cancel_right,ih,proj_cons]

theorem applyZ_ok (h : grade p.left p.right q) (hm : 2 * mass q < 2^p.width)
    (hw : 0 < p.width) (v : List ℤ) :
    applyZ p v (pack p q) =
      (q.map fun u => (v[u.1.e.z]?).getD 0 * (u.2 * basis p u.1)).sum := by
  simpa [zone_zero,proj,shifted] using applyZ_zone h hm hw v 0

#print axioms applyZ_ok
end D4.Spin.Digits
