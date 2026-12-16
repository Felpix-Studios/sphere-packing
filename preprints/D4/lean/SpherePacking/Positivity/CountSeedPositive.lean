import CountSeedAction
import CountSeedLinear
import CountGramEntry

namespace D4.Seed
open Finset

theorem rangeOK_iff (f : ℕ → Bool) (i k : ℕ) :
    rangeOK f i k = true ↔ ∀ j < k, f (i+j) = true := by
  induction k generalizing i with
  | zero => simp [rangeOK]
  | succ k ih =>
    rw [rangeOK,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,t⟩ (_|j) hj
      · exact h
      · rw [show i+(j+1) = i+1+j by omega]
        exact t j (by omega)
    · intro h
      refine ⟨h 0 (by omega),fun j hj => ?_⟩
      rw [show i.succ+j = i+(j+1) by omega]
      exact h _ (by omega)

theorem merge {f : ℕ → Bool} {i k m : ℕ} (a : rangeOK f i k = true)
    (b : rangeOK f (i+k) m = true) : rangeOK f i (k+m) = true := by
  rw [rangeOK_iff] at *
  intro j hj
  by_cases h : j < k
  · exact a j h
  · rw [show i+j = i+k+(j-k) by omega]
    exact b _ (by omega)

theorem atG_bound (w : ℕ) (g : List ℕ) (i j : ℕ) :
    (atG w g i j).natAbs ≤ 2^w := by
  let a := (g[i]?.getD 0) >>> ((w+1)*j)
  change (((a % (1 <<< (w+1)) : ℕ) : ℤ) - ↑(1 <<< w : ℕ)).natAbs ≤ 2^w
  simp only [Nat.shiftLeft_eq,one_mul]
  have h := Nat.mod_lt a (Nat.two_pow_pos (w+1))
  rw [pow_succ] at h ⊢
  omega

variable {w n d m b t : ℕ} {xs : List ℝ} {g : List ℕ} {v r : List ℤ}
  {p : Plan} {f : ℕ → ℝ}

theorem dot_rep (i k : ℕ)
    (a : ∀ j < k, Rep w xs d b (atI v j) (f j)) :
    Rep w xs d (k*(2^m*b)) (rdot m g i v k)
      (∑ j ∈ range k, (Gram.entry m g i j:ℝ) * f j) := by
  induction k with
  | zero => simpa [rdot] using Rep.empty w xs d
  | succ k ih =>
    rw [sum_range_succ,rdot,Nat.succ_mul]
    have h := ((a k (by omega)).scale (atG m g i k)).weaken
      (Nat.mul_le_mul_right b (atG_bound m g i k))
    exact (ih (fun j hj => a j (by omega))).add h

def Nonnegative (w d b : ℕ) (z : ℤ) : Prop :=
  ∀ xs : List ℝ, xs.length = 6 → ∃ val, 0 ≤ val ∧ Rep w xs d b z val

theorem Nonnegative.weaken {z : ℤ} (h : Nonnegative w d b z) (hb : b ≤ t) :
    Nonnegative w d t z := by
  intro xs len
  obtain ⟨a,ha,p⟩ := h xs len
  exact ⟨a,ha,p.weaken hb⟩

theorem Nonnegative.add {c : ℕ} {z y : ℤ} (h : Nonnegative w d b z)
    (k : Nonnegative w d c y) :
    Nonnegative w d (b+c) (z+y) := by
  intro xs len
  obtain ⟨a,ha,p⟩ := h xs len
  obtain ⟨f,hf,q⟩ := k xs len
  exact ⟨a+f,add_nonneg ha hf,p.add q⟩

theorem Nonnegative.scale {z : ℤ} (h : Nonnegative w d b z) (c : ℕ) :
    Nonnegative w d (c*b) (↑c*z) := by
  intro xs len
  obtain ⟨a,ha,p⟩ := h xs len
  exact ⟨_,mul_nonneg (by simp) ha,p.scale c⟩

end D4.Seed
