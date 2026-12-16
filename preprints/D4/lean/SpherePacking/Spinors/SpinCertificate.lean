import SpinRecordProof

/-! Reducing the two independently computed signed tables to zero
certifies the bank identity at every real argument. -/
namespace D4.Kernel.Pack
open Spin.Sparse SpinLiteral
set_option maxHeartbeats 1600000

noncomputable section
variable {p q : Bool} {L : List Packed.Spin} {s t r b c d g : Grid}
  {w : ℕ} {xs : List ℕ}

def Verified (L : List Packed.Spin) (p q : Bool) (P : Six.Poly) : Prop :=
  ∀ u v A B C D : ℝ, Six.eval u v A B C D P / denominator denom14 p q =
    value (L.map Packed.Spin.part) table14 p q u v A B C D

theorem sum_grid (L : List Packed.Spin) (p q : Bool) (u v A B C D : ℝ) :
    (L.map (fun z => Six.eval u v (A+B+C+D) (A+B-C-D) (A-B+C-D) (A-B-C+D)
      (rawGrid raw14 z p q))).sum / denominator denom14 p q =
    value (L.map Packed.Spin.part) table14 p q u v A B C D := by
  unfold value table14
  induction L with
  | nil => simp
  | cons z L ih => simp only [List.map_cons,List.sum_cons,add_div,rawGrid_eq,ih]

theorem certify (a : Assembled p q L s)
    (fst : accepts (change false) s t = true)
    (snd : accepts (change true) t r = true)
    (mid : accepts pivot r b = true)
    (third : accepts (change false) b c = true)
    (last : accepts (change true) c d = true)
    (lit : Loaded (width p q) w xs g)
    (eq : vanishing (plus d g) = true)
    (cost : afterCost (L.length*blockCost p q)+xs.length*32*2^w < 2^(width p q)) :
    Verified L p q (decode w xs) := by
  intro u v A B C D
  have right := angular_pass a fst snd mid third last u v A B C D
  have left := lit u v A B C D
  have z := (right.plus left).zero eq cost
  rw [← sub_eq_add_neg,sub_eq_zero] at z
  rw [← z,sum_grid]

theorem fallback (L : List Packed.Spin) (p q : Bool) :
    Verified L p q (expandFrom raw14 L p q) :=
  fun u v A B C D => expandFrom_eq u v A B C D denom14 raw14 L p q

#print axioms certify
#print axioms fallback
end
end D4.Kernel.Pack
