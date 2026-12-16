import SpinExpand
import CountSymm

/-!
# Numerators for the five angular contractions

For k4 the input order is 12,13,14,23,24,34. The three doubled
quantities are indexed by the partner of site 1. For k3 the first
two slots are the edges incident to the shared site.
-/

namespace D4.Kernel.Fold
open Six
open D4.Spin.Sparse (denom14 table14)

def denom (p q : Bool) : ℕ := denom14 * (2^192)^(1+p.toNat+q.toNat)

def permute (f : Exp → Exp) (p : Poly) : Poly := sort (relabel f p)

def k2 : Poly → Poly :=
  permute (fun e => ⟨e.u+e.v+e.b+e.c,0,0,0,0,0⟩)

def k3 (p : Poly) : Poly :=
  scale 2 (permute (fun e => ⟨e.u+e.c,e.v+e.b,e.d,0,0,0⟩) p)

def k4 (p : Poly) : Poly :=
  scale 2 (addAll [
    permute (fun e => ⟨e.u,e.a,e.b,e.c,e.d,e.v⟩) p,
    permute (fun e => ⟨e.a,e.u,e.b,e.c,e.v,e.d⟩) p,
    permute (fun e => ⟨e.a,e.b,e.u,e.v,e.c,e.d⟩) p])

def mixed (p : Poly) : Poly :=
  scale 2 (permute (fun e => ⟨e.u,e.a+e.b,e.c+e.d,0,0,0⟩) p)

def single : Poly → Poly :=
  permute (fun e => ⟨e.a+e.b+e.c+e.d,0,0,0,0,0⟩)

noncomputable section

theorem denom_eq (p q : Bool) : (denom p q:ℝ) = denominator denom14 p q := by
  rw [denom,denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  norm_num [Block.den]

theorem denom_pos (p q : Bool) : 0 < denom p q := by
  unfold denom denom14
  positivity

theorem eval_permute (u v a b c d u' v' a' b' c' d' : ℝ) (r : Exp → Exp)
    (h : ∀ e, mono u v a b c d (r e) = mono u' v' a' b' c' d' e) (p : Poly) :
    eval u v a b c d (permute r p) = eval u' v' a' b' c' d' p := by
  rw [permute,eval,eval_sort]
  exact eval_relabel _ _ _ _ _ _ _ _ _ _ _ _ _ h p

variable {L : List Packed.Spin} {P : Poly}

theorem k2_eq (h : P = expand L false false) (t v a b c d : ℝ) :
    eval t v a b c d (k2 P) / denom false false =
      diag (L.map Packed.Spin.part) table14 t := by
  rw [h,denom_eq,diag,← expand_eq,k2]
  congr 1
  apply eval_permute
  intro e
  simp only [mono,pow_add,pow_zero,one_pow]
  ring

theorem k3_eq (h : P = expand L false false) (u v x b c d : ℝ) :
    eval u v x b c d (k3 P) / denom false false =
      common (L.map Packed.Spin.part) table14 u v x := by
  rw [h,denom_eq,common,← expand_eq,k3,eval_num,Int.cast_ofNat,mul_div_assoc]
  congr 2
  apply eval_permute
  intro e
  simp only [mono,pow_add,pow_zero,one_pow]
  ring

theorem k4_eq (h : P = expand L false false) (x y z u v w : ℝ) :
    eval x y z u v w (k4 P) / denom false false =
      2*(value (L.map Packed.Spin.part) table14 false false x w y z u v +
        value (L.map Packed.Spin.part) table14 false false y v x z u w +
        value (L.map Packed.Spin.part) table14 false false z u x y v w) := by
  rw [h,denom_eq,← expand_eq,← expand_eq,← expand_eq,k4,eval_num,Int.cast_ofNat,
    eval_all,mul_div_assoc,← add_div,← add_div]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
  congr 2
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_ <;> apply eval_permute <;> intro e <;> simp only [mono] <;> ring

theorem mixed_eq (h : P = expand L false true) (u x y b c d : ℝ) :
    eval u x y b c d (mixed P) / denom false true =
      Kernel.cross (L.map Packed.Spin.part) table14 u x y := by
  rw [h,denom_eq,Kernel.cross,← expand_eq,mixed,eval_num,Int.cast_ofNat,mul_div_assoc]
  congr 2
  apply eval_permute
  intro e
  simp only [mono,pow_add,pow_zero,one_pow]
  ring

theorem single_eq (h : P = expand L true true) (t v a b c d : ℝ) :
    eval t v a b c d (single P) / denom true true =
      Kernel.self (L.map Packed.Spin.part) table14 t := by
  rw [h,denom_eq,Kernel.self,← expand_eq,single]
  congr 1
  apply eval_permute
  intro e
  simp only [mono,pow_add,pow_zero,one_pow]
  ring

#print axioms k2_eq
#print axioms k3_eq
#print axioms k4_eq
#print axioms mixed_eq
#print axioms single_eq
end
end D4.Kernel.Fold
