import CountSeedFast
import CountSeedPositive
import PaymentBump

namespace D4.Seed
open Finset
namespace Plan
variable {w d : ℕ} {xs : List ℝ}

variable {r : ℕ → ℤ} {f : ℕ → ℝ} {n s b t : ℕ}

theorem fast_contract (p : Plan) (hw : 0 < w) (hf : Fits w (p.mass*b))
    (h : ∀ i, Rep w xs s b (r i) (f i))
    (zero : ∀ i, n ≤ i → f i = 0) :
    Rep w xs (s+t) (p.mass*b) (p.fast w xs.length s b t r)
      (∑ i ∈ range n, p.coord xs i t * f i) := by
  induction p generalizing r f t with
  | term j c =>
    cases t with
    | zero =>
      simp only [fast,coord,Nat.beq_eq,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range]
      have hj : (if j < n then (c:ℝ) * f j else 0) = (c:ℝ) * f j := by
        split
        · rfl
        · rename_i he
          rw [zero j (by omega), mul_zero]
      rw [hj]
      exact (h j).scale c
    | succ t =>
      simp only [fast,coord,zero_mul,sum_const_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
  | add p q ph qh =>
    change Fits w ((p.mass+q.mass)*b) at hf
    rw [add_mul] at hf
    have hl : Fits w (p.mass*b) := by unfold Fits at *; omega
    have hr : Fits w (q.mass*b) := by unfold Fits at *; omega
    rw [show (Plan.add p q).mass = p.mass + q.mass from rfl,add_mul]
    simp only [fast,coord,add_mul,sum_add_distrib]
    exact (ph (t:=t) hl h zero).add (qh (t:=t) hr h zero)
  | mul j p ih =>
    cases t with
    | zero =>
      simp only [fast,coord,zero_mul,sum_const_zero]
      exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    | succ t =>
      simp only [fast,coord,mul_assoc,← mul_sum]
      have a := ih (t:=t) hf h zero
      split
      · rename_i hj
        rw [Nat.beq_eq] at hj
        subst j
        have e : Seed.bump w xs.length 0 (s+t) (p.fast w xs.length s b t r) =
            p.fast w xs.length s b t r := by cases xs <;> simp [Seed.bump]
        have u := a.bump hw hf 0
        rw [e] at u
        exact u
      · exact Unsigned.timesVar_rep a hf j
  | keep m p ih =>
    let g := fun i => if m.testBit i then f i else 0
    have hg (i : ℕ) : Rep w xs s b (restrict r m i) (g i) := by
      simp only [restrict,g]
      split
      · exact h i
      · exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
    have gz (i : ℕ) (hi : n ≤ i) : g i = 0 := by simp [g,zero i hi]
    have a := ih (t:=t) hf hg gz
    simpa only [coord,mass,fast,g,mul_ite,ite_mul,mul_zero,zero_mul] using a

end Plan
variable {w n d b t : ℕ} {xs : List ℝ} {g : List ℕ} {v r : List ℤ} {p : Plan}

end D4.Seed
