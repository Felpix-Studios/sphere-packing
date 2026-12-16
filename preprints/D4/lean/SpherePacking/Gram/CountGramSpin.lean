import CountGramSound
import CountCompact

/-! Transfer packed row checks to the original spin table. The coefficient
    ordering and every signed integer are checked against the bank itself. -/
namespace D4.Gram
open Finset

def agrees (w : Nat) (G : List Nat) (M : Packed.Matrix) : Bool :=
  (List.range M.n).all fun i =>
    (List.range M.n).all fun j =>
      let k := Table.idx (max i j) (min i j)
      Nat.blt k M.g.size && decide (Packed.decode M.g k = entry w G i j)

private lemma get_eq {w : Nat} {G : List Nat} {M : Packed.Matrix}
    (eq : agrees w G M = true) (i j : Nat) (hi : i < M.n) (hj : j < M.n) :
    Table.get (Packed.values M.g) i j = entry w G i j := by
  simp only [agrees,List.all_eq_true,List.mem_range,Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at eq
  obtain ⟨bound,result⟩ := eq i hi j hj
  rw [Table.get,Packed.values, List.getElem?_toArray, List.getElem?_map, List.getElem?_range]
  simpa using result
  exact bound

theorem to_table {w : Nat} {G : List Nat} {M : Packed.Matrix}
    (ps : Zonal.PSD (range M.n) (fun i j => (entry w G i j : ℝ)))
    (eq : agrees w G M = true) :
    Zonal.PSD (range M.n) (Table.value Block.den (Packed.values M.g)) := by
  intro x
  have h := div_nonneg (ps x) (show 0 ≤ Block.den by norm_num [Block.den])
  apply h.trans
  apply le_of_eq
  rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [Table.value,get_eq eq i j (mem_range.mp hi) (mem_range.mp hj)]
  ring

theorem to_part {w : Nat} {G : List Nat} {r : Packed.Spin}
    (ps : Zonal.PSD (range r.mat.n) (fun i j => (entry w G i j : ℝ)))
    (eq : agrees w G r.mat = true)
    (par : r.part.parity = true) : r.part.valid :=
  Kernel.Part.make par (to_table ps eq)

#print axioms to_part
end D4.Gram
