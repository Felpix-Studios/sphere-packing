import SpinMatch
import SpinRecCheck

/-! A certified recurrence node and a checked packed row imply the
original spin table contract at that row. A singleton cache suffices
for the previously proved mirror and real projection identities. -/
noncomputable section
namespace D4.Spin.Digits
open Sparse

variable {D s m j : ℕ} {src : Raw} {p : Rad} {P : State}

theorem row_ok {i k : Fin (s+1)}
    (l : p.left = m+s-k.val) (r : p.right = m+k.val)
    (hn : Node p m (s-k.val) k.val P) (hd : 0 < D) (ev : Even (m+i.val))
    (ht : trial p D s m i.val k.val P (src (m+s) m i.val k.val) = true) :
    Checked m i k (decoded D src (m+s) m i.val k.val) := by
  constructor
  · intro t ht'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht'
    simp only [trial,legal,Bool.and_eq_true,List.all_eq_true] at ht
    exact translate_parity ((ht.1.1.2 u hu).1)
  · obtain ⟨F,G,⟨q,hg,hm,hp,ef⟩,⟨u,_,_,_,eg⟩,e⟩ := hn
    have hg' : grade p.left p.right q := by
      rw [l,r,show m+s-k.val = m+(s-k.val) by omega]
      push_cast
      exact hg
    let V : Sparse.Pair := (tagPoly q,tagPoly u)
    let T : Cache := [((m,s-k.val,k.val),V)]
    have hT : Sparse.ok T := by
      intro a b c v hv
      simp only [T,List.mem_singleton,Prod.mk.injEq] at hv
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := hv
      intro x hx z
      change eval x z (tagPoly q) + x.J * eval x z (tagPoly u) = _
      rw [ef,eg]
      exact e x hx z
    have found : T.lookup (m,s-k.val,k.val) = some V := by simp [T]
    intro a b c d e f g rel
    have value := compare_eval l r hg' hm hp ht a b c d
    have out := Sparse.output_identity hT found ev rel
    dsimp only [V] at out
    rw [out] at value
    rw [decoded,translate_value,eq_div_iff (by exact_mod_cast hd.ne')]
    apply mul_left_cancel₀ (show (denom s m:ℝ) ≠ 0 from by exact_mod_cast (denom_pos _ _).ne')
    linear_combination value

def ColOK (T : Table) (m s j : ℕ) : Prop :=
  ∀ i k : Fin (s+1), k.val=j → Even (m+i.val) → k ≤ i →
    Checked m i k (T (m+s) m i.val k.val)

theorem column_ok (l : p.left = m+s-j) (r : p.right = m+j)
    (hn : Node p m (s-j) j P) (hd : 0 < D)
    (pass : column p D s m j P src = true) : ColOK (decoded D src) m s j := by
  intro i k hk ev ki
  subst j
  have ht := List.all_eq_true.mp pass i.val (List.mem_range.mpr i.isLt)
  rw [if_pos ⟨ki,Nat.even_iff.mp ev⟩] at ht
  exact row_ok l r hn hd ev ht

#print axioms column_ok
end D4.Spin.Digits
