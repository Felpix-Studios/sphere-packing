import CreditGramPositive
import CountSeedFastProof

namespace D4.Seed.Direct
open Finset
variable {w n d : ℕ} {g : List ℕ} {p : Plan}

def fastValue (w d n : Nat) (g : List Nat) (p : Plan) :=
  p.fast w 6 d (n * (2^202 * p.mass)) d (row w d n g p)

theorem fast_nonnegative
    (psd : Zonal.PSD (range n) (fun i j => (Gram.entry 202 g i j : ℝ)))
    (hw : 0 < w)
    (hf : Fits w (p.mass*(n*(2^202*p.mass)))) :
    Nonnegative w (d+d) (p.mass*(n*(2^202*p.mass))) (fastValue w d n g p) := by
  intro xs len
  let a := fun i => p.coord xs i d
  let f := fun i => if i < n then ∑ j ∈ range n, (Gram.entry 202 g i j:ℝ) * a j else 0
  have hr (i : ℕ) : Rep w xs d (n*(2^202*p.mass)) (row w d n g p i) (f i) := by
    simp only [row,Nat.blt_eq,f]
    split
    · exact dot_rep len i n
    · exact (Rep.empty _ _ _).weaken (Nat.zero_le _)
  have hz (i : ℕ) (hi : n ≤ i) : f i = 0 := if_neg (not_lt_of_ge hi)
  have h := p.fast_contract (t:=d) hw hf hr hz
  rw [len] at h
  refine ⟨_,?_,h⟩
  refine (psd a).trans (le_of_eq ?_)
  refine sum_congr rfl fun i hi => ?_
  simp only [f,if_pos (mem_range.mp hi),mul_sum,a]
  exact sum_congr rfl fun j hj => by ring

#print axioms fast_nonnegative
end D4.Seed.Direct
