import SpinMirror

/-!
# Exact integral weights for the reference row

The reference vector is real when m+i is even. Write the second factor
with X−1 in place of 1−X so that the common sign is i^(m+i).
Multiplication by (s+1)! (L+1)! clears every tensor denominator.
-/

namespace D4.Spin.Sparse

def sumInt (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

def row (s m i r : ℕ) : ℤ :=
  2^m * (-1)^((m+i)/2) *
    sumInt (r+1) (fun k => (-1)^(i-k) * i.choose k * (s-i).choose (r-k))

def fac (s L : ℕ) : ℕ := (s+1).factorial*(L+1).factorial

def dual (s m i r : ℕ) : ℤ :=
  let p := m+s-r
  2^s * row s m i r *
    (r.factorial * (s-r).factorial * p.factorial * (2*m+s-p).factorial : ℕ)

def denom (s m : ℕ) : ℕ := fac s (2*m+s) * (m+s).factorial^2

theorem denom_pos (s m : ℕ) : 0 < denom s m :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (pow_pos (Nat.factorial_pos _) _)

noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

variable {s m : ℕ} {i : Fin (s+1)}

theorem sumInt_cast (n : ℕ) (f : ℕ → ℤ) :
    (sumInt n f : ℂ) = ∑ k ∈ range n, (f k:ℂ) := by
  unfold sumInt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Int.cast_add,ih,sum_range_succ]
    simp

theorem row_ref (h : Even (m+i.val)) :
    refPoly m i =
      C (2^m * (-1:ℂ)^((m+i.val)/2)) *
      ((X+C (-1:ℂ))^i.val * (1+X)^(s-i.val)) := by
  have phase : (Complex.I)^(m+i.val) = (-1:ℂ)^((m+i.val)/2) := by
    have t : m+i.val = 2*((m+i.val)/2) := by obtain ⟨k,hk⟩ := h; omega
    conv_lhs => rw [t,pow_mul,Complex.I_sq]
  have neg : (1-X:ℂ[X]) = (-1)*(X+C (-1:ℂ)) := by rw [map_neg,map_one];ring
  rw [refPoly,neg,← phase,pow_add,← neg_one_mul Complex.I]
  simp only [mul_pow,map_mul,map_pow,map_neg,map_one]
  have c : (-1:ℂ[X])^i.val * (-1)^i.val = 1 := by
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  calc
    _ = ((-1:ℂ[X])^i.val * (-1)^i.val) *
          ((C 2 ^ m * (C Complex.I ^ m * C Complex.I ^ i.val)) *
            ((X+-1)^i.val * (1+X)^(s-i.val))) := by ring
    _ = _ := by rw [c,one_mul]

theorem row_coeff (h : Even (m+i.val)) (r : ℕ) :
    (row s m i.val r : ℂ) = (refPoly m i).coeff r := by
  rw [row_ref h,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    row,Int.cast_mul,sumInt_cast]
  simp only [coeff_X_add_C_pow,coeff_one_add_X_pow,Int.cast_mul,Int.cast_neg,Int.cast_one,
    Int.cast_ofNat,Int.cast_pow,Int.cast_natCast]

theorem row_conj (h : Even (m+i.val)) (r : ℕ) :
    conj ((refPoly m i).coeff r) = (row s m i.val r : ℂ) := by
  rw [← row_coeff h,map_intCast]

theorem fac_clear {s L : ℕ} (k : Idx s L) :
    fac s L = (s+1)*(L+1)*dim k *
      (k.1.val.factorial * (s-k.1.val).factorial * k.2.val.factorial * (L-k.2.val).factorial) := by
  rw [fac,Nat.factorial_succ,Nat.factorial_succ,dim]
  have a := Nat.choose_mul_factorial_mul_factorial (show k.1.val ≤ s by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show k.2.val ≤ L by omega)
  exact (congrArg₂ (·*·) (congrArg ((s+1)*·) a.symm) (congrArg ((L+1)*·) b.symm)).trans
    (by ring)

theorem dual_clear (h : Even (m+i.val)) (r : Fin (s+1)) :
    (dual s m i.val r.val:ℂ) * dim (diag m r) =
      (fac s (2*m+s):ℂ)*(factor s (2*m+s):ℂ) * conj ((refPoly m i).coeff r.val) := by
  rw [row_conj h,fac_clear (diag m r)]
  have a : (s:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have b : ((2:ℂ)*m+s)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*m+s)
  unfold factor dual
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_one,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,diag]
  field_simp [a,b]

def innerZ (m : ℕ) (i : Fin (s+1)) (F : ℂ[X]) : ℂ :=
  ∑ r : Fin (s+1), (dual s m i.val r.val:ℂ)*F.coeff r.val

theorem innerZ_contract (h : Even (m+i.val)) (F : ℂ[X]) :
    innerZ m i F = (fac s (2*m+s):ℂ) * (factor s (2*m+s):ℂ) * contract m i F := by
  simp only [innerZ,contract,mul_sum]
  apply sum_congr rfl
  intro r _
  have ne : (dim (diag m r):ℂ) ≠ 0 := by exact_mod_cast (dim_pos _).ne'
  rw [← mul_div_assoc,← mul_assoc,← dual_clear h r]
  field_simp

#print axioms row_coeff
#print axioms dual_clear
#print axioms innerZ_contract
end
end D4.Spin.Sparse
