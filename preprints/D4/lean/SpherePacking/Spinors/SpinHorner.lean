import SpinSix

/-!
# Exact multivariate composition by nested Horner evaluation

The trailing coordinates need not be independent. Each stage consumes
one exponent and groups the remaining monomials by that exponent.
This prevents expansion of every product of powers separately.
-/

namespace D4.Six
open Finset

def height (k : Exp → ℕ) (p : Poly) : ℕ :=
  p.foldl (fun n x => max n (k x.1 + 1)) 0

theorem height_cons (k : Exp → ℕ) (e : Exp) (z : ℤ) (p : Poly) :
    height k ((e,z)::p) = max (k e+1) (height k p) := by
  let step : ℕ → Item → ℕ := fun n x => max n (k x.1+1)
  have aux (n : ℕ) : p.foldl step (max (k e+1) n) = max (k e+1) (p.foldl step n) := by
    induction p generalizing n with
    | nil => rfl
    | cons t p ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      simp only [step,max_assoc]
  rw [height,List.foldl_cons,height,max_comm 0]
  exact aux 0

def coeff (k : Exp → ℕ) (r : Exp → Exp) (p : Poly) (i : ℕ) : Poly :=
  relabel r (p.filter fun x => k x.1 = i)

def horner (X : Poly) (f : ℕ → Poly) : ℕ → ℕ → Poly
  | 0, _ => []
  | n+1, j => plus (f j) (mul X (horner X f n (j+1)))

def axis (k : Exp → ℕ) (r : Exp → Exp) (X : Poly) (f : Poly → Poly) (p : Poly) : Poly :=
  horner X (fun i => f (coeff k r p i)) (height k p) 0

noncomputable section

variable (u v a b c d : ℝ)

theorem eval_horner (X : Poly) (f : ℕ → Poly) (n j : ℕ) :
    eval u v a b c d (horner X f n j) =
      ∑ i ∈ range n, eval u v a b c d (f (j+i)) * eval u v a b c d X ^ i := by
  induction n generalizing j with
  | zero => simp [horner,eval_zero]
  | succ n ih =>
    rw [horner,eval_add,eval_prod,ih,sum_range_succ',mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show j+1+i=j+(i+1) by omega,pow_succ]
    ring

theorem coeff_sum (k : Exp → ℕ) (r : Exp → Exp) (g : Exp → ℝ) (x : ℝ)
    (p : Poly) (n : ℕ) (bound : height k p ≤ n) :
    ∑ i ∈ range n, apply g (coeff k r p i) * x ^ i =
      apply (fun e => g (r e) * x ^ k e) p := by
  induction p with
  | nil => simp [coeff,relabel,empty]
  | cons t p ih =>
    obtain ⟨e,z⟩ := t
    rw [height_cons,max_le_iff] at bound
    have hk := mem_range.mpr bound.1
    have c (i : ℕ) : apply g (coeff k r ((e,z)::p) i) =
        (if k e=i then (z:ℝ)*g (r e) else 0) + apply g (coeff k r p i) := by
      by_cases h : k e = i <;> simp [coeff,relabel,h,head]
    simp_rw [c,add_mul,ite_mul,zero_mul]
    rw [sum_add_distrib,ih bound.2,sum_ite_eq_of_mem _ _ _ hk,head]
    ring

theorem eval_axis (k : Exp → ℕ) (r : Exp → Exp) (X : Poly) (f : Poly → Poly)
    (g : Exp → ℝ) (h : ∀ p, eval u v a b c d (f p) = apply g p) (p : Poly) :
    eval u v a b c d (axis k r X f p) =
      apply (fun e => g (r e)*eval u v a b c d X ^ k e) p := by
  rw [axis,eval_horner]
  simp only [Nat.zero_add,h]
  exact coeff_sum _ _ _ _ _ _ le_rfl

theorem eval_axis_at (k : Exp → ℕ) (r : Exp → Exp) (X : Poly) (f : Poly → Poly)
    (g g' : Exp → ℝ) (h : ∀ p, eval u v a b c d (f p) = apply g p)
    (e : ∀ i, g (r i)*eval u v a b c d X ^ k i = g' i) (p : Poly) :
    eval u v a b c d (axis k r X f p) = apply g' p := by
  rw [eval_axis _ _ _ _ _ _ _ _ _ _ _ h,funext e]

#print axioms eval_horner
#print axioms coeff_sum
#print axioms eval_axis_at
end
end D4.Six
