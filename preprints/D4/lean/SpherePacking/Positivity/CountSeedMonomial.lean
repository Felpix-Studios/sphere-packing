import CountSeedPlan
import CountSeedBump

namespace D4.Seed

def mon : List ℝ → List ℕ → ℝ
  | [], _ => 1
  | _, [] => 1
  | x::xs, e::es => x^e * mon xs es

lemma inc_length (es : List ℕ) (j : ℕ) : (inc es j).length = es.length := by
  induction es generalizing j with
  | nil => simp [inc]
  | cons e es ih => cases j <;> simp [inc,ih]

lemma inc_sum (es : List ℕ) (j : ℕ) : (inc es j).sum ≤ es.sum + 1 := by
  induction es generalizing j with
  | nil => simp [inc]
  | cons e es ih =>
    cases j with
    | zero => simp only [inc,List.sum_cons]; omega
    | succ j => simpa [inc,add_assoc] using Nat.add_le_add_left (ih j) e

lemma mon_inc (xs : List ℝ) (es : List ℕ) (hl : es.length = xs.length) (j : ℕ) :
    mon xs (inc es j) = mon xs es * var xs j := by
  induction xs generalizing es j with
  | nil => simp [mon,var]
  | cons x xs ih =>
    cases es with
    | nil => simp at hl
    | cons a as =>
      cases j with
      | zero => simp [mon,var,inc,pow_succ]; ring
      | succ j =>
        simp only [List.length_cons,Nat.succ.injEq] at hl
        simp [mon,inc,ih as hl j,var,mul_assoc]

lemma rank_zero (es : List ℕ) : rank 0 es = 0 := by
  induction es with
  | nil => rfl
  | cons a es ih => simp [rank,ih]

lemma mon_zero (xs : List ℝ) (es : List ℕ) (hs : es.sum = 0) : mon xs es = 1 := by
  induction es generalizing xs with
  | nil => cases xs <;> simp [mon]
  | cons e es ih =>
    simp only [List.sum_cons,Nat.add_eq_zero_iff] at hs
    cases xs <;> simp [mon, hs.1, ih _ hs.2]

lemma mon_start (xs : List ℝ) : mon xs (List.replicate xs.length 0) = 1 :=
  mon_zero _ _ (by simp)

lemma Rep.monomial (w : ℕ) (xs : List ℝ) (es : List ℕ)
    (hl : es.length = xs.length) (d : ℕ) (hs : es.sum ≤ d) (c : ℤ) :
    Rep w xs d c.natAbs (c <<< (w * rank d es)) (mon xs es * c) := by
  induction xs generalizing es d with
  | nil =>
    have h : es = [] := by simpa using hl
    subst es
    simpa [rank,mon] using (Rep.nil (w:=w) (d:=d) (z:=c) le_rfl)
  | cons x xs ih =>
    induction d generalizing es with
    | zero =>
      have e := Nat.eq_zero_of_le_zero hs
      rw [rank_zero,mon_zero _ _ e,mul_zero,one_mul]
      change Rep _ _ _ _ (c <<< 0) _
      rw [Int.shiftLeft_zero]
      exact .zero le_rfl
    | succ d hd =>
      cases es with
      | nil => simp at hl
      | cons e es =>
        simp only [List.length_cons,Nat.succ.injEq] at hl
        cases e with
        | zero =>
          simp only [List.sum_cons,zero_add] at hs
          have a := (ih es hl (d+1) hs).trailing x
          change Rep _ _ _ _ ((c <<< (w * rank (d+1) es)) <<< bits w (xs.length+1) d) _ at a
          rw [← Int.shiftLeft_add] at a
          simp only [rank, Nat.sub_zero, Nat.beq_eq, reduceCtorEq, if_false,
            Nat.add_sub_cancel,hl,mon,pow_zero,one_mul]
          simpa [bits,Nat.mul_add,Int.shiftLeft_eq] using a
        | succ e =>
          have le : (e::es).sum ≤ d := by simp only [List.sum_cons] at hs ⊢; omega
          have a := (hd (e::es) (by simp [hl]) le).leading
          simp only [rank,Nat.succ_sub_succ_eq_sub,mon] at a ⊢
          rw [pow_succ']
          simpa only [mul_assoc] using a

#print axioms Rep.monomial
end D4.Seed
