import SpinRecords

/-! Decode list segments, then use integer comparisons on the difference
between the transformed bank numerator and the supplied polynomial. -/
namespace D4.Kernel.Pack
open SpinLiteral
set_option maxHeartbeats 1400000

theorem segment_len (w n a : ℕ) : (segment w n a).length ≤ n := by
  induction n generalizing a with
  | zero => exact le_refl _
  | succ n ih =>
    rw [SpinLiteral.segment]
    split
    · simp
    · rw [List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem decode_len (w : ℕ) (s : List ℕ) : (decode w s).length ≤ s.length*32 := by
  induction s with
  | nil => exact le_refl _
  | cons a s ih =>
    simp only [decode,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [add_comm _ 32]
    exact Nat.add_le_add (segment_len _ _ _) ih

noncomputable section
variable {w d : ℕ} {s t : List ℕ} {p q r : Grid}

def Loaded (w d : ℕ) (s : List ℕ) (p : Grid) : Prop :=
  ∀ u v A B C D : ℝ, Series w u v (angular A B C D)
    p (s.length*32*2^d) (-Six.eval u v A B C D (decode d s))

theorem cell_ok (w : ℕ) {e : Six.Item} (h : ready d e = true) (u v A B C D : ℝ) :
    Series w u v (angular A B C D) (cell w e) (2^d)
      (-((e.2:ℝ) * Six.mono u v A B C D e.1)) := by
  simp only [ready,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨i,j⟩,g⟩,k⟩ := h
  change e.2.natAbs ≤ (1:ℕ) <<< d at k
  rw [Nat.shiftLeft_eq,one_mul] at k
  have rad := (Rad.mono (w:=w) (u:=u) (v:=v) e.1.u e.1.v (-e.2)).weaken i j
    (show (-e.2).natAbs ≤ 2^d by rw [Int.natAbs_neg]; exact k)
  have a := Series.one rad (angular A B C D) (address e.1.a e.1.b e.1.c e.1.d)
  rw [angular_eq g,Int.cast_neg] at a
  unfold cell Six.mono
  convert a using 1
  ring

theorem stored_ok (h : stored w d s p = true) : Loaded w d s p := by
  intro u v A B C D
  simp only [stored,Bool.and_eq_true,List.all_eq_true] at h
  rw [← agrees_eq h.2]
  have a := Series.parts (f:=cell w)
    (z:=fun e => -((e.2:ℝ) * Six.mono u v A B C D e.1)) (decode d s)
    (fun e he => cell_ok _ (h.1 e he) _ _ _ _ _ _)
  have eq (l : Six.Poly) :
      (l.map (fun e => -((e.2:ℝ) * Six.mono u v A B C D e.1))).sum =
        -Six.eval u v A B C D l := by
    induction l <;> simp_all only [Six.eval,Six.apply,List.map_cons,List.map_nil,List.sum_nil,
      List.sum_cons,neg_add,neg_zero]
  rw [eq] at a
  exact a.inc (Nat.mul_le_mul_right _ (decode_len _ _))

theorem Loaded.join (a : Loaded w d s p) (e : Loaded w d t q)
    (h : agrees (plus p q) r = true) : Loaded w d (s++t) r := by
  intro u v A B C D
  rw [← agrees_eq h]
  simp only [List.length_append,Nat.add_mul,Six.eval,Six.apply,decode,List.flatMap_append,
    List.map_append,List.sum_append,neg_add]
  exact (a _ _ _ _ _ _).plus (e _ _ _ _ _ _)

#print axioms stored_ok
#print axioms Loaded.join
end
end D4.Kernel.Pack
