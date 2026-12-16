import CountGramCalc
import CountGramEntry

/-! Correctness of the packed dot product. Forward and reversed words
    use the same digits. The middle coefficient is the ordinary dot
    product. A global coefficient bound excludes carry from below. -/
namespace D4.Gram
open Finset

lemma base_formula (p : Params) : p.base = 2 ^ p.q := by
  change 1 <<< p.q = _
  simp [Nat.shiftLeft_eq]

lemma digits_repr (p : Params) (n x y s : Nat) (h : digits p n x y s = true) :
    ∃ f : Nat → Nat, (∀ i < n, f i < p.cap) ∧
      x = ∑ i ∈ range n, f i * p.base ^ i ∧
      y = ∑ i ∈ range n, f i * p.base ^ (n - 1 - i) ∧
      s = ∑ i ∈ range n, f i := by
  induction n generalizing x y s with
  | zero =>
    simp only [digits,Bool.and_eq_true,Nat.beq_eq] at h
    refine ⟨fun _ => 0,?_⟩
    simp [h.1.1,h.1.2,h.2]
  | succ n ih =>
    rw [digits] at h
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] at h
    let a := x >>> (p.q*n)
    change ((a < p.cap ∧ a = y % p.base) ∧ a ≤ s) ∧
      digits p n (x - (a <<< (p.q*n))) (y >>> p.q) (s-a) = true at h
    obtain ⟨u,hu,hx,hy,hs⟩ := ih _ _ _ h.2
    let f := fun i : Nat => if i = n then a else u i
    have eq (i : Nat) (hi : i ∈ range n) : f i = u i :=
      if_neg (mem_range.mp hi).ne
    have fn : f n = a := if_pos rfl
    refine ⟨f,?_,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|e
      · rw [eq i (mem_range.mpr lt)]
        exact hu i lt
      · rw [e,fn]
        exact h.1.1.1
    · have hm : a * p.base ^ n ≤ x := by
        rw [base_formula,← pow_mul]
        simp only [a,Nat.shiftRight_eq_div_pow]
        exact Nat.div_mul_le_self _ _
      rw [Nat.shiftLeft_eq,pow_mul,← base_formula] at hx
      rw [sum_range_succ,fn,← Nat.sub_add_cancel hm, hx]
      congr 1
      exact sum_congr rfl fun i hi => by rw [eq i hi]
    · rw [sum_range_succ,fn,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
      have e : ∑ i ∈ range n, f i * p.base ^ (n - i) = p.base * (y >>> p.q) := by
        rw [hy,mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have ilt := mem_range.mp hi
        rw [eq i hi,show n - i = n - 1 - i + 1 by omega,pow_succ]
        ring
      rw [e,h.1.1.2,Nat.shiftRight_eq_div_pow,← base_formula,Nat.div_add_mod]
    · rw [sum_range_succ,fn,← Nat.sub_add_cancel h.1.2,hs]
      congr 1
      exact sum_congr rfl fun i hi => (eq i hi).symm

private theorem bounded_sum {n : Nat} (f : Nat → Nat) (c : Nat)
    (h : ∀ i ∈ range n, f i ≤ c) : ∑ i ∈ range n, f i ≤ n * c := by
  simpa using sum_le_card_nsmul (range n) f c h

theorem packed_dot (n B cap : Nat) (f g : Nat → Nat) (hn : 0 < n)
    (hb : n*n*(cap*cap) < B)
    (hf : ∀ i < n, f i < cap) (hg : ∀ i < n, g i < cap) :
    ((∑ i ∈ range n, f i * B ^ i) * (∑ j ∈ range n, g j * B ^ (n-1-j))) /
       B ^ (n-1) % B = ∑ i ∈ range n, f i * g i := by
  have bp : 0 < B := Nat.zero_lt_of_lt hb
  let N := n-1
  let L := fun i j => if i < j then f i*g j*B^(i+(N-j)) else 0
  let H := fun i j => if j < i then f i*g j*B^(i-j-1) else 0
  let lo := ∑ i ∈ range n, ∑ j ∈ range n, L i j
  let hi := ∑ i ∈ range n, ∑ j ∈ range n, H i j
  let dot := ∑ i ∈ range n, f i * g i
  have product (i j : Nat) (u : i ∈ range n) (v : j ∈ range n) :
      f i * B^i * (g j * B^(N-j)) =
      L i j + B^N * ((if i = j then f i*g i else 0) + B * H i j) := by
    have lim := mem_range.mp v
    rw [show f i * B^i * (g j * B^(N-j)) = f i*g j * B^(i+(N-j)) by rw [pow_add]; ring]
    rcases lt_trichotomy i j with h|h|h
    · simp [L,H,h,h.ne,not_lt.mpr h.le]
    · subst j
      rw [show i+(N-i) = N by unfold N; omega]
      simp [L,H,mul_comm]
    · rw [show i+(N-j) = N+1+(i-j-1) by unfold N; omega,pow_add,pow_succ]
      simp only [L,H,if_pos h,if_neg h.ne',if_neg (not_lt.mpr h.le)]
      ring
  have decomp : (∑ i ∈ range n, f i * B ^ i) * (∑ j ∈ range n, g j * B ^ (n-1-j)) =
      lo + B^N * (dot + B * hi) := by
    rw [sum_mul_sum]
    unfold lo hi dot
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i u => ?_
    rw [show f i*g i = ∑ j ∈ range n, if i=j then f i*g i else 0 by simp [u]]
    simp only [← mul_sum]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j v => product i j u v
  have top : dot < B := by
    apply lt_of_le_of_lt _ hb
    exact le_trans (bounded_sum _ (cap*cap) fun i u =>
      Nat.mul_le_mul (hf i (mem_range.mp u)).le (hg i (mem_range.mp u)).le)
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))
  have bottom : lo < B ^ N := by
    apply (Nat.mul_lt_mul_right bp).mp
    have le : lo * B ≤ n*n*(cap*cap) * B^N := by
      unfold lo
      simp only [sum_mul]
      rw [show n*n*(cap*cap) * B^N = n*(n*(cap*cap*B^N)) by ring]
      apply bounded_sum
      intro i u
      apply bounded_sum
      intro j v
      unfold L
      split
      · rename_i lt
        rw [mul_assoc,← pow_succ]
        apply Nat.mul_le_mul (Nat.mul_le_mul (hf i (mem_range.mp u)).le (hg j (mem_range.mp v)).le)
        have lim := mem_range.mp v
        exact Nat.pow_le_pow_right bp (by unfold N; omega)
      · simp
    rw [mul_comm (B^N)]
    exact lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_right hb (by positivity))
  rw [decomp,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt bottom,
      zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt top]

#print axioms packed_dot
#print axioms digits_repr
end D4.Gram
