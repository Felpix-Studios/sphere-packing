import SpinContract

/-!
# Soundness of the finite coefficient comparison

A source table consists of integer numerators with one strictly positive
denominator. The test compares complete coefficient lists after exact
cross multiplication. It also checks that the four length corrections
are integral and nonnegative, validating the later physical substitution.
-/

namespace D4.Spin.Sparse

abbrev Raw := ℕ → ℕ → ℕ → ℕ → Poly

def parityOK (l m i j : ℕ) (k : Exp) : Bool :=
  let p := (l-i-(k.a+k.c))/2
  let q := (m+i-(k.b+k.d))/2
  let r := (l-j-(k.a+k.b))/2
  let t := (m+j-(k.c+k.d))/2
  decide (l-i = k.a+k.c+2*p ∧ m+i = k.b+k.d+2*q ∧
    l-j = k.a+k.b+2*r ∧ m+j = k.c+k.d+2*t ∧ k.z = 0)

noncomputable section

def translate (D l m i j : ℕ) (u : Item) : Term where
  coeff := u.2 / (D:ℝ)
  u := u.1.a
  v := u.1.b
  w := u.1.c
  z := u.1.d
  p := (l-i-(u.1.a+u.1.c))/2
  q := (m+i-(u.1.b+u.1.d))/2
  r := (l-j-(u.1.a+u.1.b))/2
  t := (m+j-(u.1.c+u.1.d))/2

def decoded (D : ℕ) (src : Raw) : Table :=
  fun l m i j => (src l m i j).map (translate D l m i j)

variable {N D s m : ℕ} {i j : Fin (s+1)} {src : Raw} {T : Cache}

theorem translate_parity {u : Item} (r : parityOK (m+s) m i.val j.val u.1 = true) :
    (translate D (m+s) m i.val j.val u).Valid m i j := by
  simp only [parityOK,decide_eq_true_eq] at r
  simp only [Term.Valid,translate]
  exact ⟨(show m+(s-i.val)=m+s-i.val by omega).trans r.1,r.2.1,
    (show m+(s-j.val)=m+s-j.val by omega).trans r.2.2.1,r.2.2.2.1⟩

theorem translate_value (D l m i j : ℕ) (p : Poly) (a b c d : ℝ) :
    top (p.map (translate D l m i j)) a b c d = realVal a b c d p / D := by
  induction p with
  | nil => simp [top,realVal]
  | cons u p ih =>
    unfold top realVal at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [Term.top,translate,pure]
    ring

#print axioms translate_parity
end
end D4.Spin.Sparse
