import SpinWeights

/-!
# Contracting integral model rows and restoring the real coordinates

For each monomial, use the weight at its z degree. The phase correction
is the real part of i to the sum of the b and d degrees. Terms beyond
degree s cannot enter the contraction.
-/

namespace D4.Spin.Sparse

def phase (n : ℕ) : ℤ :=
  match n%4 with
  | 0 => 1
  | 2 => -1
  | _ => 0

def Exp.erase (i : Exp) : Exp := ⟨i.a,i.b,i.c,i.d,0⟩

def weights (s m i : ℕ) : List ℤ := (List.range (s+1)).map (dual s m i)

def project (w : List ℤ) (u : Item) : Item :=
  (u.1.erase, (w[u.1.z]?.getD 0) * u.2 * phase (u.1.b+u.1.d))

def output (s m i : ℕ) (p : Poly) : Poly :=
  let w := weights s m i
  collect (p.map (project w))

noncomputable section
open Polynomial Finset

def pure (a b c d : ℝ) (k : Exp) : ℝ := a^k.a*b^k.b*c^k.c*d^k.d

def realVal (a b c d : ℝ) (p : Poly) : ℝ :=
  (p.map fun u => (u.2:ℝ)*pure a b c d u.1).sum

theorem realVal_cast (a b c d : ℝ) (p : Poly) :
    (realVal a b c d p:ℂ) = apply (fun k => (pure a b c d k:ℂ)) p := by
  induction p with
  | nil => simp [realVal,empty]
  | cons u p ih =>
    rw [head]
    unfold realVal at ih ⊢
    simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,ih,Complex.ofReal_mul,
      Complex.ofReal_intCast]

theorem realVal_collect (a b c d : ℝ) (p : Poly) :
    realVal a b c d (collect p) = realVal a b c d p := by
  apply Complex.ofReal_injective
  rw [realVal_cast,realVal_cast,eval_collect]

theorem phase_re (n : ℕ) : (Complex.I^n).re = (phase n:ℝ) := by
  rw [Complex.I_pow_eq_pow_mod]
  unfold phase
  have d := Nat.mod_lt n (by decide : 0 < 4)
  generalize n%4 = k at *
  interval_cases k <;> simp

theorem base_re (a b c d e f g : ℝ) (k : Exp) :
    (base (embed a b c d e f g) k).re =
    (phase (k.b+k.d) : ℝ) * pure a b c d k.erase := by
  have e : base (embed a b c d e f g) k =
      Complex.I^(k.b+k.d) * (pure a b c d k.erase:ℂ) := by
    simp only [base,embed,pure,Exp.erase,pow_add,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [e,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,phase_re,mul_zero,sub_zero]

theorem get_weights (s m i r : ℕ) :
    (weights s m i)[r]?.getD 0 = if r ≤ s then dual s m i r else 0 := by
  by_cases h : r ≤ s
  · rw [if_pos h,getElem?_pos _ _ (by simp [weights];omega)]
    simp [weights]
  · rw [if_neg h,getElem?_neg _ _ (by simp [weights];omega)];rfl

variable {s : ℕ}

theorem innerZ_add (m : ℕ) (i : Fin (s+1)) (F G : ℂ[X]) :
    innerZ m i (F+G) = innerZ m i F + innerZ m i G := by
  simp only [innerZ,coeff_add,mul_add,sum_add_distrib]

theorem innerZ_single (m : ℕ) (i : Fin (s+1)) (u : Item) (x : Coord) :
    innerZ m i (C ((u.2:ℂ)*base x u.1) * X^u.1.z) =
      (((weights s m i.val)[u.1.z]?.getD 0):ℂ) * ((u.2:ℂ)*base x u.1) := by
  rw [get_weights]
  by_cases h : u.1.z ≤ s
  · rw [if_pos h,innerZ,sum_eq_single (⟨u.1.z,by omega⟩ : Fin (s+1))]
    · rw [coeff_C_mul_X_pow,if_pos rfl]
    · intro j _ ne
      have a : j.val ≠ u.1.z := fun q => ne (Fin.ext q)
      rw [coeff_C_mul_X_pow,if_neg a,mul_zero]
    · simp
  · rw [if_neg h,innerZ,Int.cast_zero,zero_mul]
    apply sum_eq_zero
    intro j _
    have a : j.val ≠ u.1.z := by omega
    rw [coeff_C_mul_X_pow,if_neg a,mul_zero]

theorem real_projection (m : ℕ) (i : Fin (s+1)) (a b c d e f g : ℝ) (p : Poly) :
    (innerZ m i (asPoly (embed a b c d e f g) p)).re = realVal a b c d (output s m i.val p) := by
  unfold output
  rw [realVal_collect]
  induction p with
  | nil => simp [asPoly,realVal,innerZ]
  | cons u p ih =>
    have ad (x : Coord) : asPoly x (u::p) = C ((u.2:ℂ)*base x u.1)*X^u.1.z + asPoly x p := by
      simp [asPoly]
    rw [ad,innerZ_add,Complex.add_re,ih,innerZ_single]
    simp only [realVal,List.map_cons,List.sum_cons,project,Int.cast_mul,Complex.mul_re,
      Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,base_re]
    ring

theorem output_identity {m : ℕ} {i j : Fin (s+1)} {T : Cache} {p : Pair}
    (h : ok T) (r : T.lookup (m,s-j.val,j.val) = some p) (ev : Even (m+i.val))
    {a b c d e f g : ℝ} (q : Relations a b c d e f g) :
    realVal a b c d (output s m i.val p.1) =
      (denom s m:ℝ) * ((rawScore m i j refFrame (model a b c d e f g) +
        rawScore m i j refFrame (model a b c d e f (-g)))/2) := by
  rw [← real_projection m i a b c d e f g,innerZ_contract ev,denom,Nat.cast_mul,
    Nat.cast_pow,mul_assoc ((fac s (2*m+s)):ℝ),mirror_score h r q i]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]

#print axioms phase_re
#print axioms innerZ_single
#print axioms output_identity
end
end D4.Spin.Sparse
