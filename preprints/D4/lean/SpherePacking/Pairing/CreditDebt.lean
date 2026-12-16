import CreditElementary
import Mathlib.Data.Nat.Choose.Basic

/-!
# Negative part of a high elementary function

First replace each tight slack by h after charging one negative entry.
An induction adds back the nonnegative loose entries. This avoids choosing
a representative negative factor separately for each monomial.
-/
noncomputable section
namespace D4.Pin.Charge.Quartet
open Physical
set_option maxHeartbeats 600000

theorem gap_pos : 0 < gap := by norm_num [gap]

def debt (x : ℝ) := max 0 (-x)
def due (xs : List ℝ) := (xs.map debt).sum
def unitE (m j : ℕ) := elementary (List.replicate m gap) j

lemma unit_pos (m j : ℕ) : 0 ≤ unitE m j := by
  apply nonneg_elementary
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  exact gap_pos.le

lemma due_pos (xs : List ℝ) : 0 ≤ due xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (le_max_left 0 (-x)) ih

lemma due_step (x : ℝ) (xs : List ℝ) : due (x::xs) = debt x + due xs := rfl

lemma unit_next (m j : ℕ) : unitE (m+1) (j+1) = unitE m (j+1) + gap * unitE m j := by
  rw [unitE,List.replicate_succ,elementary]
  rfl

lemma unit_formula (m j : ℕ) : unitE m j = m.choose j * gap^j := by
  induction m generalizing j with
  | zero =>
    cases j <;> simp [unitE,elementary]
  | succ m ih =>
    cases j with
    | zero => simp [unitE,elementary_zero]
    | succ j =>
      rw [unit_next,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

lemma abs_e {xs : List ℝ} (h : ∀ x ∈ xs, |x| ≤ gap) (j : ℕ) :
    |elementary xs j| ≤ unitE xs.length j := by
  induction xs generalizing j with
  | nil => exact le_of_eq (by cases j <;> simp [unitE,elementary])
  | cons x xs ih =>
    have hh := ih (fun y hy => h y (by simp [hy]))
    cases j with
    | zero => simp [unitE,elementary_zero]
    | succ j =>
      rw [elementary,List.length_cons,unit_next]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (hh _) (mul_le_mul (h x (by simp)) (hh _) (abs_nonneg _) gap_pos.le)

lemma times_bound {x z m b : ℝ} (hx : |x| ≤ gap) (hz : |z| ≤ m)
    (hb : -z ≤ b) (bn : 0 ≤ b) : -(x*z) ≤ debt x * m + gap * b := by
  rcases le_total 0 x with p|p
  · rw [debt,max_eq_left (neg_nonpos.mpr p),zero_mul,zero_add,← mul_neg]
    exact (mul_le_mul_of_nonneg_left hb p).trans (mul_le_mul_of_nonneg_right (abs_le.mp hx).2 bn)
  rw [debt,max_eq_right (neg_nonneg.mpr p),← neg_mul]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (abs_le.mp hz).2 (neg_nonneg.mpr p))
    (mul_nonneg gap_pos.le bn)

lemma tight_bound {xs : List ℝ} (h : ∀ x ∈ xs, |x| ≤ gap) (j : ℕ) :
    -elementary xs (j+1) ≤ due xs * unitE (xs.length-1) j := by
  induction xs generalizing j with
  | nil => simp [elementary,due]
  | cons x xs ih =>
    have hc := fun y hy => h y (List.mem_cons_of_mem x hy)
    have hh := ih hc
    have h₀ := hh j
    rw [elementary,neg_add,due_step,add_mul,List.length_cons,Nat.add_sub_cancel]
    have hx := h x (by simp)
    cases j with
    | zero =>
      simp only [elementary_zero,unitE,mul_one] at *
      linarith only [h₀,show -x ≤ debt x from le_max_right _ _]
    | succ j =>
      have p := times_bound hx (abs_e hc (j+1)) (hh j)
        (mul_nonneg (due_pos _) (unit_pos _ _))
      by_cases e : xs.length = 0
      · have f := List.length_eq_zero_iff.mp e
        subst xs
        simp [elementary,due,unitE]
      rw [show unitE xs.length (j+1) = unitE (xs.length-1) (j+1) +
          gap * unitE (xs.length-1) j by
            simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] using
              unit_next (xs.length-1) j] at p ⊢
      linarith only [p,h₀]

lemma add_loose {xs ys : List ℝ} (p : ∀ x ∈ xs, 0 ≤ x)
    (h : ∀ x ∈ ys, |x| ≤ gap) (j : ℕ) :
    -elementary (xs++ys) (j+1) ≤
      due ys * elementary (xs++List.replicate (ys.length-1) gap) j := by
  induction xs generalizing j with
  | nil => exact tight_bound h j
  | cons x xs ih =>
    have g := ih fun y hy => p y (List.mem_cons_of_mem x hy)
    have hx := p x (by simp)
    rw [List.cons_append,List.cons_append,elementary]
    cases j with
    | zero =>
      have l := g 0
      simp only [elementary_zero,mul_one] at l ⊢
      linarith only [l,hx]
    | succ j =>
      rw [elementary,neg_add,mul_add]
      apply add_le_add (g _)
      rw [← mul_neg,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (g _) hx

#print axioms tight_bound
#print axioms add_loose
end D4.Pin.Charge.Quartet
