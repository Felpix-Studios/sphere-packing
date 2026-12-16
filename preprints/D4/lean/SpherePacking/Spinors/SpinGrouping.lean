import SpinPieceProof
import SpinExpandBase

/-! Rearranging the ordinary columns of each block by angular label.
An augmented block has exactly one extra coefficient at angular label zero. -/
namespace D4.Kernel.Pack
open Spin.Sparse Finset
set_option maxHeartbeats 1600000

noncomputable section
variable {r : Packed.Spin} {i j : ℕ}

theorem split_range (m n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*n), f i = ∑ a ∈ range m, ∑ i ∈ range n, f (a*n+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

def priceAt (r : Packed.Spin) (p : Bool) (x : ℝ) (i : ℕ) : ℝ :=
  (price r p i:ℝ)*x^index r p i

theorem ordinary_last (s : Shape r) (a : i < order r*r.count) : isLast r i = false := by
  have z := s.size
  unfold isLast
  cases e : r.extra
  · simp
  · rw [e] at z
    simp only [Bool.toNat_true] at z
    simp [show i+1 ≠ r.mat.n by omega]

theorem extra_last (s : Shape r) (h : r.extra = true) :
    isLast r (order r*r.count) = true := by
  simp [isLast,s.size,h]

theorem group_ordinary (s : Shape r) (x : ℝ) (f : ℕ → Fin (r.s+1) → ℝ) :
    ∑ i ∈ range (order r*r.count), priceAt r false x i * f i (col r i) =
    ∑ i ∈ range r.count, ∑ a ∈ range (order r), x^a * f (a*r.count+i) (idx r i) := by
  rw [split_range,sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun a ha => ?_
  have g := mem_range.mp ha
  have t := mem_range.mp hi
  have k := Nat.mul_le_mul_right r.count (show a+1 ≤ order r by omega)
  rw [Nat.succ_mul] at k
  have h := ordinary_last s (show a*r.count+i < order r*r.count by omega)
  have q : (a*r.count+i)/r.count = a := by
    rw [add_comm,Nat.add_mul_div_right _ _ s.pos,Nat.div_eq_of_lt t,zero_add]
  have u : (a*r.count+i)%r.count = i := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt t]
  simp [priceAt,price,index,h,col,q,u,idx,colIndex]

theorem group_price (s : Shape r) (p : Bool) (x : ℝ) (f : ℕ → Fin (r.s+1) → ℝ) :
    ∑ i ∈ range r.mat.n, priceAt r p x i * f i (col r i) =
    ∑ i ∈ range (labels r p), ∑ a ∈ range (levels r p),
      ((amp r p:ℝ)*x^a)*f (loc r p i a) (idx r i) := by
  rw [s.size,sum_range_add]
  cases p
  · rw [group_ordinary s]
    have h : ∑ i ∈ range r.extra.toNat,
        priceAt r false x (order r*r.count+i) * f (order r*r.count+i)
          (col r (order r*r.count+i)) = 0 := by
      cases e : r.extra
      · simp
      · simp [priceAt,price,extra_last s e]
    simp only [h,add_zero,labels,levels,loc,amp,Bool.false_eq_true,ite_false,
      Nat.cast_one,one_mul]
  · have h : ∑ i ∈ range (order r*r.count), priceAt r true x i * f i (col r i) = 0 :=
      sum_eq_zero fun i hi => by simp [priceAt,price,ordinary_last s (mem_range.mp hi)]
    rw [h,zero_add]
    cases e : r.extra
    · simp [labels,e]
    · have eq : r.mat.n-1 = order r*r.count := by simp [s.size,e]
      simp [priceAt,price,index,labels,e,extra_last s e,col,levels,loc,amp,idx,colIndex,
        s.plain e,eq]

#print axioms group_price
end
end D4.Kernel.Pack
