import CreditPrice
import CreditRows

/-! # The quartet price in terms of the six elementary multipliers

Use zero-based indices j=0,...,5 for coefficients of e_(j+1).
Every low-order coefficient is nonnegative. Charge the remaining ones
at once, then pass to the face price used by the matching theorem.
-/
noncomputable section
namespace D4.Pin.Charge.Quartet
open Finset Physical
set_option maxHeartbeats 700000

def bill (s : List ℝ) (A : ℕ → ℝ) :=
  ∑ j ∈ range 6, elementary s (j+1) * A j

def quote (xs : List ℝ) (m : ℕ) (A : ℕ → ℝ) :=
  ∑ j ∈ range 6, if xs.length ≤ j then price xs m j * A j else 0

def amount (t : List ℝ) := (t.map excess).sum
def rate₄ : ℝ := 1501/1000

variable {A : ℕ → ℝ} {xs ys t : List ℝ}

lemma quote_pos (p : ∀ x ∈ xs, 0 ≤ x) (a : ∀ j ∈ range 6, 0 ≤ A j) (m : ℕ) :
    0 ≤ quote xs m A := by
  refine sum_nonneg fun i hi => ?_
  split
  · exact mul_nonneg (mul_nonneg (weight_pos _ p)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg gap_pos.le _))) (a i hi)
  exact le_rfl

theorem combined (p : ∀ x ∈ xs, gap ≤ x) (h : ∀ y ∈ ys, |y| ≤ gap)
    (l : ∀ y ∈ ys, -gap/10 ≤ y) (size : xs.length + ys.length ≤ 6)
    (a : ∀ j ∈ range 6, 0 ≤ A j) :
    -bill (xs++ys) A ≤ due ys * quote xs (ys.length-1) A := by
  rw [bill,quote,mul_sum,← sum_neg_distrib]
  refine sum_le_sum fun j hj => ?_
  split
  · rename_i e
    rw [← neg_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (high_order (fun x hx => gap_pos.le.trans (p x hx)) h j e) (a _ hj)
  · rename_i e
    rw [mul_zero]
    exact neg_nonpos.mpr (mul_nonneg (nonnegative p l size _ (by omega)) (a _ hj))

theorem amount_pos (ls : List ℝ) : 0 ≤ amount ls := by
  induction ls with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (le_max_left 0 (t-1/2)) ih

theorem due_le (s : ∀ x ∈ t, -1 ≤ x ∧ x ≤ upper) :
    due (t.map slack) ≤ rate₄ * amount t := by
  induction t with
  | nil => simp [amount,due]
  | cons x t ih =>
    obtain ⟨l,u⟩ := s x (by simp)
    have p := ih fun y hy => s y (List.mem_cons_of_mem x hy)
    have e : debt (slack x) ≤ rate₄ * excess x := by
      unfold debt rate₄
      exact max_le (mul_nonneg (by norm_num) (le_max_left _ _)) (by linarith only [high_cost l u])
    rw [List.map_cons,due_step,show amount (x::t) = excess x + amount t by rfl,mul_add]
    exact add_le_add e p

lemma bill_perm {s t : List ℝ} (p : s.Perm t) (A : ℕ → ℝ) : bill s A = bill t A := by
  apply sum_congr rfl
  intro i hi
  rw [S4.elem_perm p]

theorem priced (s : ∀ x ∈ t, -1 ≤ x ∧ x ≤ upper) (size : t.length = 6)
    (split : (xs++ys).Perm (t.map slack))
    (p : ∀ x ∈ xs, gap ≤ x) (h : ∀ y ∈ ys, |y| ≤ gap)
    (a : ∀ j ∈ range 6, 0 ≤ A j) (b : rate₄ * quote xs (ys.length-1) A ≤ 1/1600) :
    -bill (t.map slack) A ≤ amount t/1600 := by
  have n := split.length_eq
  rw [List.length_append,List.length_map,size] at n
  have l (y : ℝ) (hy : y ∈ ys) : -gap/10 ≤ y := by
    have g := split.mem_iff.mp (List.mem_append.mpr (Or.inr hy))
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp g
    exact (slack_bounds (s x hx).1 (s x hx).2).1
  have d : due ys ≤ rate₄ * amount t := by
    apply le_trans _ (due_le s)
    rw [due,due,← (split.map debt).sum_eq,List.map_append,List.sum_append]
    exact le_add_of_nonneg_left (due_pos xs)
  rw [← bill_perm split A]
  refine (combined p h l n.le a).trans ?_
  have g := mul_le_mul_of_nonneg_right d
    (quote_pos (fun x hx => gap_pos.le.trans (p x hx)) a (ys.length-1))
  linarith only [g,mul_le_mul_of_nonneg_left b (amount_pos t)]

lemma unpriced (s : ∀ x ∈ t, 0 ≤ slack x) (a : ∀ j ∈ range 6, 0 ≤ A j) :
    -bill (t.map slack) A ≤ amount t/1600 := by
  have p : 0 ≤ bill (t.map slack) A := by
    refine sum_nonneg fun i hi => mul_nonneg (nonneg_elementary ?_ _) (a i hi)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact s y hy
  exact le_trans (neg_nonpos.mpr p) (div_nonneg (amount_pos t) (by norm_num))

theorem boundary (x y z u v w : ℝ) :
    Tuple.boundary face x y z u v w = alpha * (amount [x,y,z,u,v,w] / 1600) := by
  simp only [Tuple.boundary,Tuple.mean,face,amount,excess,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  ring

theorem price_to_fee {x y z u v w F : ℝ}
    (h : -bill ([x,y,z,u,v,w].map slack) A ≤ amount [x,y,z,u,v,w]/1600)
    (r : F + alpha * bill ([x,y,z,u,v,w].map slack) A ≤ fee4) :
    F - Tuple.boundary face x y z u v w ≤ fee4 := by
  rw [boundary]
  linarith only [r,mul_le_mul_of_nonneg_left h (show 0 ≤ alpha by unfold alpha; positivity)]

#print axioms priced
#print axioms unpriced
#print axioms price_to_fee
end D4.Pin.Charge.Quartet
