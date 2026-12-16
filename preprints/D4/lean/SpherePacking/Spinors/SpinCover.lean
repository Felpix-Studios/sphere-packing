import SpinColumnProof

/-! Exact ranges suffice for the table contract. The column predicate
includes every required row with the other parity condition. -/
noncomputable section
namespace D4.Spin.Digits
abbrev Key := ℕ × ℕ × ℕ

def required (N : ℕ) : List Key :=
  (List.range (N/2+1)).flatMap fun m =>
    (List.range (N-2*m+1)).flatMap fun s =>
      ((List.range (s+1)).filter fun j => (m+j)%2 == 0).map fun j => (m,s,j)

def AllCols (T : Table) (L : List Key) :=
  ∀ k ∈ L, ColOK T k.1 k.2.1 k.2.2

variable {N : ℕ} {T : Table} {L : List Key}

theorem AllCols.empty (T : Table) : AllCols T [] := by simp [AllCols]

theorem AllCols.cons {m s j : ℕ} (h : ColOK T m s j) (r : AllCols T L) :
    AllCols T ((m,s,j)::L) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hk
  · exact h
  · exact r k hk

theorem AllCols.pass (h : AllCols T L) (e : required N = L) : Table.Pass T N := by
  intro s m i j degree a b ji
  refine h (m,s,j.val) ?_ i j rfl a ji
  rw [← e]
  refine List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨j.val,?_,rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, beq_iff_eq.mpr (Nat.even_iff.mp b)⟩

#print axioms AllCols.pass
end D4.Spin.Digits
