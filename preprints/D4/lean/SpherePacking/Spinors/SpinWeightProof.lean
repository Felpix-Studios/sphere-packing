import SpinPackBank
import SpinRadix

/-! Verification of rectangular coefficient matrices evaluated at the
signed radix. The endpoint column, if present, has a single weight. -/
namespace D4.Kernel.Pack
open Finset
set_option maxHeartbeats 1200000

structure Shape (r : Packed.Spin) : Prop where
  pos : 0 < r.count
  cols : r.count ≤ 8
  rows : order r ≤ 9
  size : r.mat.n = order r*r.count+r.extra.toNat
  bits : r.mat.g.width ≤ 200
  amplitude : r.amp ≤ 2^192
  plain : r.extra = true → r.m = 0
  span : r.m%2+2*(r.count-1) ≤ r.s

theorem shape {r : Packed.Spin} (h : regular r = true) : Shape r := by
  rw [regular,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩

variable {r : Packed.Spin} {w n i j a b : ℕ} {u v : ℝ}

theorem Shape.labels (h : Shape r) (p : Bool) : Pack.labels r p ≤ 8 := by
  cases p
  · exact h.cols
  · simp [Pack.labels]; cases r.extra <;> decide

theorem Shape.levels (h : Shape r) (p : Bool) : Pack.levels r p ≤ 9 := by
  cases p
  · exact h.rows
  · change 1 ≤ 9; decide

theorem Shape.amp (h : Shape r) (p : Bool) : Pack.amp r p ≤ extraBudget p := by
  cases p
  · change 1 ≤ 1; decide
  · exact h.amplitude

theorem Shape.bound (h : Shape r) (p : Bool) (hi : i < Pack.labels r p) :
    colIndex r i ≤ r.s := by
  have a := h.span
  have t := h.pos
  have s : Pack.labels r p ≤ r.count := by
    cases p
    · exact le_refl _
    · change r.extra.toNat ≤ r.count
      cases r.extra <;> simp
      omega
  unfold colIndex
  omega

theorem digit_eq (r : Packed.Spin) (i j : ℕ) :
    digit r i j = Table.get (Packed.values r.mat.g) i j := by
  let n := Table.idx (max i j) (min i j)
  simp only [digit,Table.get,Packed.values,List.getElem?_toArray,Nat.blt_eq]
  by_cases a : n < r.mat.g.size
  · simp [n] at a
    rw [if_pos a,List.getElem?_map,List.getElem?_range a]
    rfl
  · have b : ¬ n < (List.range r.mat.g.size).length := by simpa using a
    rw [if_neg a,List.getElem?_map,List.getElem?_eq_none (by simpa using a)]
    rfl

theorem decode_bound (g : Packed.Data) (i : ℕ) :
    (Packed.decode g i).natAbs < 2^g.width := by
  let n := (g.words[i/16]?.getD 0) >>> (g.width*(i%16))
  have h : n % (1 <<< g.width) < 2^g.width := by
    rw [Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (by positivity)
  change (Packed.signed (n % (1 <<< g.width))).natAbs < _
  unfold Packed.signed
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> omega

theorem Shape.digit (h : Shape r) (i j : ℕ) : (Pack.digit r i j).natAbs ≤ 2^200 := by
  simp only [Pack.digit]
  split
  · exact (decode_bound _ _).le.trans (Nat.pow_le_pow_right (by decide) h.bits)
  · simp

theorem Shape.field (h : Shape r) (p q : Bool) (i j a b : ℕ) :
    (Pack.field r p q i j a b).natAbs ≤ fee p q := by
  simp only [Pack.field,Int.natAbs_mul,Int.natAbs_natCast,fee]
  exact Nat.mul_le_mul (Nat.mul_le_mul (h.digit _ _) (h.amp p)) (h.amp q)

theorem rad_sum {f : ℕ → ℤ} {g : ℕ → ℝ} {d : ℕ}
    (h : ∀ k < n, Rad w u v i j d (f k) (g k)) :
    Rad w u v i j (n*d) (sumInt f n) (∑ k ∈ range n, g k) := by
  induction n with
  | zero => rw [sumInt,sum_range_zero,zero_mul]; exact .zero _ _ _ _ _
  | succ n ih =>
    rw [sumInt,sum_range_succ,Nat.succ_mul]
    exact (ih fun k hk => h k (by omega)).add (h n (by omega))

noncomputable def kernel (r : Packed.Spin) (p q : Bool) (i j : ℕ) (u v : ℝ) : ℝ :=
  ∑ a ∈ range (levels r p), ∑ b ∈ range (levels r q),
    (field r p q i j a b:ℝ)*u^a*v^b

theorem Shape.group (h : Shape r) (p q : Bool) (w i j : ℕ) (u v : ℝ) :
    Rad w u v (Pack.levels r p-1) (Pack.levels r q-1) (groupCost p q)
      (Pack.group w r p q i j) (kernel r p q i j u v) := by
  unfold Pack.group kernel
  refine Rad.weaken (b:=Pack.levels r p*(Pack.levels r q * fee p q))
    (rad_sum ?_) (le_refl _) (le_refl _)
    (Nat.mul_le_mul (h.levels p) (Nat.mul_le_mul_right _ (h.levels q)))
  intro a ha
  refine rad_sum fun b hb => ?_
  exact (Rad.mono a b _).weaken (by omega) (by omega) (h.field _ _ _ _ _ _)

#print axioms Shape.group
#print axioms digit_eq
end D4.Kernel.Pack
