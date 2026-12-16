import PaymentProduct
import PaymentLinear
import CountOrbitCache
import CountFaces

/-!
# Evaluation of the elementary symmetric weights

The initial array has one representative for each elementary degree.
For each entry x of the list of weights, update a[j] to a[j]+x*a[j+1].
The result at index zero is the sum of the elementary polynomials times
the representatives. Thus it suffices to multiply by a single edge or
minor at each step. Only the elementary polynomials need a sign.
-/
namespace D4.Seed
open Six Frac Quartet.Orbit Physical
noncomputable section

def roll (a : List ℝ) : List ℝ → ℕ → ℝ
  | [], j => a[j]?.getD 0
  | x::xs, j => roll a xs j + x * roll a xs (j+1)

private theorem gone {xs : List ℝ} {j : ℕ} (h : xs.length < j) : elementary xs j = 0 := by
  induction xs generalizing j with
  | nil => simp [elementary,show j ≠ 0 by omega]
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons] at h
      rw [elementary,ih (by omega),ih (by omega),mul_zero,add_zero]

open Finset in
theorem roll_sum (a xs : List ℝ) (j : ℕ) :
    roll a xs j = ∑ i ∈ range (xs.length+1), elementary xs i * a[j+i]?.getD 0 := by
  induction xs generalizing j with
  | nil => simp [roll,elementary]
  | cons x xs ih =>
    rw [roll,ih,ih,List.length_cons,Finset.sum_range_succ' _ (xs.length+1),mul_sum]
    simp only [elementary,one_mul,Nat.add_zero,add_mul,Finset.sum_add_distrib]
    have h₁ :
        ∑ i ∈ range (xs.length+1), elementary xs i * a[j+i]?.getD 0 =
        (∑ i ∈ range (xs.length+1), elementary xs (i+1) * a[j+(i+1)]?.getD 0) +
          a[j]?.getD 0 := by
      have e := Finset.sum_range_succ' (fun i => elementary xs i * a[j+i]?.getD 0) (xs.length+1)
      rw [Finset.sum_range_succ,gone (by omega),zero_mul,add_zero] at e
      cases xs <;> simp [elementary] at e ⊢ <;> exact e
    rw [h₁,add_right_comm]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,show j+(i+1)=j+1+i by omega]

theorem roll_nonneg {a xs : List ℝ} (ha : ∀ v ∈ a, 0 ≤ v)
    (hx : ∀ j, 0 ≤ elementary xs j) : 0 ≤ roll a xs 0 := by
  rw [roll_sum]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hx _)
  cases e : a[0+i]? with
  | none => exact le_rfl
  | some v => exact ha v (List.mem_of_getElem? e)

namespace Rotate
variable {w s b c : ℕ} {z q : ℤ} {k : ℝ} {p : Frac} {ps : List Frac}

theorem blank (w s : ℕ) (k : ℝ) : Represents w s 0 0 k (combine []) := by
  intro x y r u v t
  simpa [Quartet.Orbit.combine,num_eq] using Rep.empty w [x,y,r,u,v,t] s

theorem attach (h : Represents w s b z k p) (g : Represents w s c q k (combine ps)) :
    Represents w s (b+c) (z+q) k (combine (p::ps)) := by
  intro x y r u v t
  change Rep _ _ _ _ _ (k * atR x y r u v t (p + combine ps))
  rw [add_eq,mul_add]
  exact (h x y r u v t).add (g x y r u v t)

theorem dyadic (H : ∀ x y r u v t, Rep w [x,y,r,u,v,t] s b z (eval x y r u v t p.p))
    (hd : p.d = 2^304) : Represents w s b z ((2:ℝ)^304) p := by
  have h := raw_rep H
  rw [hd,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem symmetric (h : Represents w s b z k p)
    (hb : Fits w (6*b)) (eq : Unsigned.sym w b s z = q) :
    Represents w s (24*b) q (24*k) (S4.sym4 p) := by
  rw [←eq]
  exact Unsigned.sym_rep hb h
end Rotate

#print axioms roll_nonneg
#print axioms Rotate.attach
#print axioms Rotate.symmetric
end
end D4.Seed
