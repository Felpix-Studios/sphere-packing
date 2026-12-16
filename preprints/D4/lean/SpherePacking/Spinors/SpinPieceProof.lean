import SpinLiftProof

/-! Grouping together the equal angular entries in one packed block. -/
namespace D4.Kernel.Pack
open Spin.Sparse Finset
set_option maxHeartbeats 1200000

def idx (r : Packed.Spin) (i : ℕ) : Fin (r.s+1) :=
  ⟨colIndex r i % (r.s+1), Nat.mod_lt _ (by omega)⟩

noncomputable section
variable {r : Packed.Spin} {w i j : ℕ} {p q : Bool}

theorem idx_val (s : Shape r) (a : i < labels r p) :
    (idx r i).val = colIndex r i :=
  Nat.mod_eq_of_lt (by have := s.bound _ a; omega)

def termAt (r : Packed.Spin) (p q : Bool) (i j : ℕ) (u v A B C D : ℝ) :=
  kernel r p q i j u v *
    Six.eval u v A B C D (Six.rawEntry raw14 r.s r.m (idx r i) (idx r j))

theorem piece_ok (s : Shape r) (a : i < labels r p) (b : j < labels r q)
    (h : pieceFits r p q i j = true) (w : ℕ) (u v A B C D : ℝ) :
    Series w u v (angular A B C D) (piece w r p q i j) (pieceCost p q)
      (termAt r p q i j u v A B C D) := by
  have c : idx r j ≤ idx r i ↔ j ≤ i := by
    rw [Fin.le_def,idx_val s a,idx_val s b]
    unfold colIndex
    omega
  simp only [piece,pieceFits,Nat.ble_eq,termAt,Six.rawEntry,c,idx_val s a,idx_val s b,
    Nat.add_comm r.m r.s] at h ⊢
  split
  · rename_i e
    rw [if_pos e] at h
    exact pull_ok (s.group p q w i j u v) A B C D h
  · rename_i e
    rw [if_neg e] at h
    rw [Six.eval_exchange]
    exact pull_ok (s.group p q w i j u v) A B C D h

theorem sum_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

theorem Series.range {u v : ℝ} {F : ℕ → ℝ} {s : ℕ → Grid} {f : ℕ → ℝ} {b n : ℕ}
    (g : ∀ i < n, Series w u v F (s i) b (f i)) :
    Series w u v F (Pack.parts s (List.range n)) (n*b) (∑ i ∈ Finset.range n, f i) := by
  have t := Series.parts (f:=s) (z:=f) (List.range n) (fun i hi => g i (List.mem_range.mp hi))
  rw [List.length_range,sum_range] at t
  exact t

def chunkAt (r : Packed.Spin) (p q : Bool) (u v A B C D : ℝ) :=
  ∑ i ∈ range (labels r p), ∑ j ∈ range (labels r q), termAt r p q i j u v A B C D

theorem chunk_ok (h : bounded p q r = true) (w : ℕ) (u v A B C D : ℝ) :
    Series w u v (angular A B C D) (chunk w p q r) (blockCost p q)
      (chunkAt r p q u v A B C D) := by
  simp only [bounded,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have s := shape h.1
  refine Series.inc (b:=labels r p * (labels r q*pieceCost p q)) ?_
    (Nat.mul_le_mul (s.labels p) (Nat.mul_le_mul_right _ (s.labels q)))
  unfold chunkAt chunk
  exact Series.range fun i a => Series.range fun j b =>
    piece_ok s a b (h.2 i a j b) _ _ _ _ _ _ _

#print axioms chunk_ok
end
end D4.Kernel.Pack
