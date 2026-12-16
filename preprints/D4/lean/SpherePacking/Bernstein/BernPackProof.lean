import BernPack
import BernFaces

namespace D4.BernBlock

theorem gather_bound (b w n q : Nat) :
    gather b w n q < 2^(width w * 2^n) := by
  induction n generalizing q with
  | zero =>
    simp only [gather, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_zero, Nat.mul_one,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))
  | succ n ih =>
    rw [gather, Nat.shiftLeft_eq 1 n, Nat.one_mul]
    have he : width w * 2^(n+1) = width w*2^n + width w*2^n := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [he, Nat.pow_add]
    have hlt := Nat.two_pow_pos (width w*2^n)
    rw [← Nat.pow_add]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq _ (width w*2^n), Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (ih _) hlt

private theorem lane_mask {b q i n : Nat} (hi : i < n) :
    lane b (q &&& ((1 <<< (b*n))-1)) i = lane b q i := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
  have h := lane_group b q n 0 i hi
  simpa only [Nat.mul_zero, Nat.zero_add, lane, Nat.pow_zero, Nat.div_one] using h.symm

private theorem lane_above {b q i n : Nat} (h : q < 2^(b*n)) (hi : n ≤ i) :
    lane b q i = 0 := by
  rw [lane, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b hi))), Nat.zero_mod]

theorem gather_lane {b w : Nat} (hw : w ≤ b) (n q i : Nat) (hi : i < 2^n) :
    lane (width w) (gather b w n q) i = digit b q i / 2^(b-w) := by
  induction n generalizing q i with
  | zero =>
    have i0 : i = 0 := by simp only [Nat.pow_zero] at hi; omega
    subst i
    simp only [gather,lane,digit,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    have he : 2^(b+1) = 2^(b-w) * 2^(w+1) := by
      rw [← Nat.pow_add,show b-w+(w+1)=b+1 by omega]
    rw [he,Nat.mod_mul_right_div_self,Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _))
        (show 2^(w+1) < 2^(width w) from Nat.pow_lt_pow_right (by decide) (by unfold width; omega)))]
  | succ n ih =>
    rw [gather,Nat.shiftLeft_eq 1 n,Nat.one_mul,lane_or]
    by_cases h : i < 2^n
    · rw [lane_shl_low h,Nat.or_zero,ih _ i h,digit_mod,lane_mask h,← digit_mod]
    · have hh : i-2^n < 2^n := by rw [Nat.pow_succ] at hi; omega
      rw [lane_above (gather_bound _ _ n _) (by omega : 2^n ≤ i), Nat.zero_or,
        show i = 2^n + (i-2^n) by omega,lane_shl,ih _ _ hh,digit_mod, lane_shr,← digit_mod]

theorem narrow_digit {b w : Nat} (hw : w ≤ b) (q i : Nat) (hi : i < 4913) :
    digit w (narrow b w q) i = digit b q i / 2^(b-w) := by
  rw [digit_mod, narrow, gather_lane hw 13 q i (by omega)]
  have ht : digit b q i < 2^(b+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [show 2^(b+1) = 2^(b-w)*2^(w+1) by rw [← Nat.pow_add,show b-w+(w+1)=b+1 by omega]] at ht
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ht)

#print axioms narrow_digit
end D4.BernBlock
