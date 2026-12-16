import SpinGrouping

/-! The packed matrix sum is the full spinor numerator before the
linear change in the four angular variables. -/
namespace D4.Kernel.Pack
open Spin.Sparse Finset
set_option maxHeartbeats 1600000
noncomputable section

variable {r : Packed.Spin} {p q : Bool}

theorem double_group (s : Shape r) (p q : Bool) (u v : ℝ)
    (f : Fin (r.s+1) → Fin (r.s+1) → ℝ) :
    (∑ i ∈ range r.mat.n, ∑ j ∈ range r.mat.n,
      priceAt r p u i * (priceAt r q v j * ((digit r i j:ℝ) * f (col r i) (col r j)))) =
    ∑ i ∈ range (labels r p), ∑ j ∈ range (labels r q),
      kernel r p q i j u v * f (idx r i) (idx r j) := by
  simp only [← mul_sum]
  rw [group_price s p u (fun i k => ∑ j ∈ range r.mat.n,
    priceAt r q v j * ((digit r i j:ℝ) * f k (col r j)))]
  refine sum_congr rfl fun i _ => ?_
  have g (a : ℕ) := group_price s q v
    (fun j l => (digit r (loc r p i a) j:ℝ) * f (idx r i) l)
  simp only [g,mul_sum,kernel,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [field,Int.cast_mul,Int.cast_natCast]
  ring

theorem chunk_eq (s : Shape r) (p q : Bool) (u v A B C D : ℝ) :
    chunkAt r p q u v A B C D = Six.eval u v A B C D (rawGrid raw14 r p q) := by
  let f (k l : Fin (r.s+1)) := Six.eval u v A B C D (Six.rawEntry raw14 r.s r.m k l)
  unfold chunkAt termAt
  rw [← double_group s p q u v f]
  simp only [rawGrid,Six.eval_all,List.map_map,Function.comp_def,sum_range]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [rawTerm,Six.eval_bump,Six.eval_num,Int.cast_mul,Six.mono,pow_zero,priceAt,
    digit_eq,Six.entries,Vector.getElem_ofFn,f]
  ring

theorem matrix_ok (h : bounded p q r = true) (w : ℕ) (u v A B C D : ℝ) :
    Series w u v (angular A B C D) (chunk w p q r) (blockCost p q)
      (Six.eval u v A B C D (rawGrid raw14 r p q)) := by
  rw [← chunk_eq (shape (Bool.and_eq_true_iff.mp h).1)]
  exact chunk_ok h _ _ _ _ _ _ _

#print axioms matrix_ok
end
end D4.Kernel.Pack
