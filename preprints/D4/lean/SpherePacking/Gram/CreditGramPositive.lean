import CreditGramCalc
import CountSeedGood

namespace D4.Seed.Direct
open Finset

variable {w n d : ℕ} {xs : List ℝ} {g : List ℕ} {p : Plan}

theorem dot_rep (hw : xs.length = 6) (i k : ℕ) :
    Rep w xs d (k*(2^202*p.mass)) (dot w d g p i k)
      (∑ j ∈ range k, (Gram.entry 202 g i j:ℝ) * p.coord xs j d) := by
  induction k with
  | zero => simpa [dot] using Rep.empty w xs d
  | succ k ih =>
    rw [sum_range_succ,dot,Nat.succ_mul]
    have h := (p.projected_rep (w:=w) (xs:=xs) (d:=d) k).scale (atG 202 g i k)
    rw [Plan.projected,hw] at h
    exact ih.add (h.weaken (Nat.mul_le_mul_right p.mass (atG_bound 202 g i k)))

theorem positive
    (psd : Zonal.PSD (range n) (fun i j => (Gram.entry 202 g i j : ℝ)))
    (hw : 0 < w)
    (hf : Fits w (p.mass*(n*(2^202*p.mass)))) :
    Nonnegative w (d+d) (p.mass*(n*(2^202*p.mass))) (value w d n g p) := by
  intro xs len
  let a := fun i => p.coord xs i d
  let f := fun i => if i < n then ∑ j ∈ range n, (Gram.entry 202 g i j:ℝ) * a j else 0
  have hr (i : ℕ) : Rep w xs d (n*(2^202*p.mass)) (row w d n g p i) (f i) := by
    simp only [row,Nat.blt_eq,f]
    split
    · exact dot_rep len i n
    · exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
  have hz (i : ℕ) (hi : n ≤ i) : f i = 0 := if_neg (not_lt_of_ge hi)
  have h := p.contract (t:=d) hw hf hr hz
  rw [len] at h
  refine ⟨_,?_,h⟩
  refine (psd a).trans (le_of_eq ?_)
  refine sum_congr rfl fun i hi => ?_
  simp only [f,if_pos (mem_range.mp hi),mul_sum,a]
  exact sum_congr rfl fun j hj => by ring

#print axioms positive
end D4.Seed.Direct
