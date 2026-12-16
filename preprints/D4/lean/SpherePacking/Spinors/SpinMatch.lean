import SpinReadZ
import SpinInjective
import SpinQuery

/-! The tested integer equality implies an identity of all evaluations
after reversing the phase on the proposed row. -/
namespace D4.Spin.Digits
open Sparse

def given (p : Rad) (d : ℕ) (v : Poly) : Lanes :=
  v.map fun u => (rowSlot p u.1, (d:ℤ) * (u.2 * phase (u.1.b+u.1.d)))

def actual (p : Rad) (D : ℕ) (w : List ℤ) (q : Terms) : Lanes :=
  q.map fun u => (u.1.lo p, (D:ℤ) * (w[u.1.e.z]?).getD 0 * u.2)

theorem get_bound (w : List ℤ) (i : ℕ) : ((w[i]?).getD 0).natAbs ≤ amplitude w := by
  induction w generalizing i with
  | nil => simp [amplitude]
  | cons x w ih =>
    cases i with
    | zero => simp [amplitude]
    | succ i =>
      simp only [amplitude,List.map_cons,List.sum_cons,List.getElem?_cons_succ]
      exact (ih i).trans (Nat.le_add_left _ _)

theorem actual_bound (p : Rad) (D : ℕ) (w : List ℤ) (q : Terms) :
    lnorm (actual p D w q) ≤ D * amplitude w * mass q := by
  induction q with
  | nil => simp [lnorm,actual,mass]
  | cons u q ih =>
    simp only [actual,lnorm,List.map_cons,List.sum_cons,Int.natAbs_mul,Int.natAbs_natCast,
      mass,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (get_bound w u.1.e.z))) ih

theorem given_bound (p : Rad) (d : ℕ) (v : Poly) :
    lnorm (given p d v) = d * rowMass v := by
  simp [lnorm,given,rowMass,Function.comp_def,Int.natAbs_mul,sumLeft]

noncomputable section
variable {p : Rad} {q : Terms} {D d s m i j : ℕ} {v : Poly}

theorem read_actual (D : ℕ) (w : List ℤ)
    (h : grade p.left p.right q) (hm : 2 * mass q < 2^p.width) (hw : 0 < p.width) :
    read (actual p D w q) (fun n => ((2:ℤ)^p.width)^n) = D * applyZ p w (pack p q) := by
  rw [applyZ_ok h hm hw w]
  simp [read,actual,basis,Function.comp_def,mul_assoc,pow_mul,sumLeft]

theorem read_given (p : Rad) (d : ℕ) (v : Poly) :
    read (given p d v) (fun n => ((2:ℤ)^p.width)^n) = d * represent p v := by
  induction v with
  | nil => simp [read,given,represent]
  | cons u v ih =>
    unfold read given at ih ⊢
    simp only [List.map_cons,List.sum_cons,Int.cast_id,represent,sw,Int.shiftLeft_eq,pow_mul] at ih ⊢
    rw [ih]
    ring

def atSlot (p : Rad) (a b c d : ℝ) (n : ℕ) : ℝ :=
  let k := unLo p n
  (phase (k.b + k.d) : ℝ) * pure a b c d k

theorem actual_eval (D s m i : ℕ) (a b c d : ℝ)
    (h : grade p.left p.right q) :
    read (actual p D (weights s m i) q) (atSlot p a b c d) =
      D * realVal a b c d (output s m i (tagPoly q)) := by
  rw [output,realVal_collect]
  simp only [read,actual,realVal,tagPoly,List.map_map,Function.comp_def,sumLeft]
  congr 1
  apply List.map_congr_left
  intro u hu
  have e := (Tag.fits_lo (show fits p u.1 from h u hu)).2
  simp only [atSlot,e,project,Exp.erase,Int.cast_mul,Int.cast_natCast]
  ring

theorem given_eval (d' : ℕ) (a b c d : ℝ)
    (l : p.left = m+s-j) (r : p.right = m+j)
    (h : ∀ u ∈ v, legal s m i j u.1 = true) :
    read (given p d' v) (atSlot p a b c d) = d' * realVal a b c d v := by
  simp only [read,given,realVal,List.map_map,Function.comp_def,sumLeft]
  congr 1
  apply List.map_congr_left
  intro u hu
  obtain ⟨_,e,k⟩ := rowSlot_ok l r (h u hu)
  have k' : (phase (u.1.b+u.1.d) : ℝ) * phase (u.1.b+u.1.d) = 1 := by exact_mod_cast k
  simp only [atSlot,e,Int.cast_mul,Int.cast_natCast]
  linear_combination d' * (u.2:ℝ) * pure a b c d u.1 * k'

theorem compare_eval {P : State}
    (l : p.left = m+s-j) (r : p.right = m+j)
    (hg : grade p.left p.right q) (hm : mass q ≤ P.w) (hp : pack p q = P.v.1)
    (ok : trial p D s m i j P v = true) (a b c d : ℝ) :
    D * realVal a b c d (output s m i (tagPoly q)) = denom s m * realVal a b c d v := by
  simp only [trial,equal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hw,hb⟩,he⟩,size⟩,eq⟩ := ok
  rw [← actual_eval D s m i a b c d hg,← given_eval _ a b c d l r he]
  refine transfer (w:=p.width) (m:=p.cells) _ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact (Tag.fits_lo (show fits p t.1 from hg t ht)).1
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact (rowSlot_ok l r (he t ht)).1
  · rw [given_bound]
    exact lt_of_le_of_lt (Nat.add_le_add_right
      ((actual_bound _ _ _ _).trans (Nat.mul_le_mul_left _ hm)) _) size
  · rw [read_given,read_actual _ _ hg ((Nat.mul_le_mul_left 2 hm).trans_lt hb) hw,hp]
    exact eq

#print axioms compare_eval
end
end D4.Spin.Digits
