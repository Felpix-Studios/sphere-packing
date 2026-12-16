import WordSquareCalc
import CountQSound

/-! A degree bound and a signed radix identity suffice for certifying
nonnegative sums of squares with arbitrary proposed dyadic roots. -/
noncomputable section
namespace D4.Credit.Triple.Squares

def constant (a q : ℕ) : ℝ :=
  ((Nat.mod q (Nat.shiftLeft 1 (Nat.succ a)) : ℕ) : ℝ) -
    (Nat.shiftLeft 1 a : ℕ)

def rowValue (x : ℝ) (a : ℕ) : ℕ → ℕ → ℝ
  | 0, q => constant a q
  | n+1, q => constant a q + x*rowValue x a n (Nat.shiftRight q (Nat.succ a))

def planeValue (x y : ℝ) (a : ℕ) : ℕ → ℕ → ℝ
  | 0, q => constant a q
  | n+1, q => rowValue x a (n+1) q +
    y*planeValue x y a n (Nat.shiftRight q (Nat.mul (Nat.succ a) (Nat.add n 2)))

def eval (x y z : ℝ) (a : ℕ) : ℕ → ℕ → ℝ
  | 0, q => constant a q
  | n+1, q => planeValue x y a (n+1) q + z*eval x y z a n (Nat.shiftRight q (skip a n))

def Packed.value (p : Packed) (x y z : ℝ) : ℝ :=
  eval x y z p.bits p.degree p.word / ((Nat.shiftLeft 1 168 : ℕ) : ℝ)

def Packed.Nonnegative (p : Packed) := ∀ x y z, 0 ≤ p.value x y z

variable {w a b n q r : ℕ} {x y z t : ℝ} {p : Code}

lemma shift_ok (D : Degree) (h : Good w x y z p t) :
    Good w x y z (shift w D p) (D.value x y z * t) := by
  have e := (Good.mono D 1).mul h
  rw [Int.cast_one,one_mul] at e
  have f : (Code.mono w D 1).times p = shift w D p := by
    change (⟨(1 <<< (w*D.key))*p.plus + 0*p.minus,
      (1 <<< (w*D.key))*p.minus + 0*p.plus,1*p.size,D.add p.deg⟩ : Code) =
        ⟨p.plus <<< (w*D.key),p.minus <<< (w*D.key),p.size,D.add p.deg⟩
    simp [Nat.shiftLeft_eq,Nat.mul_comm]
  rwa [← f]

lemma scalar_ok (a q : ℕ) : Good w x y z (scalar a q) (constant a q) := by
  let m := Nat.mod q (Nat.shiftLeft 1 (Nat.succ a))
  let o := Nat.shiftLeft 1 a
  have e := (Q.fixed_good (w:=w) (x:=x) (y:=y) (z:=z) (m:ℤ)).add
    (Q.fixed_good (o:ℤ)).neg
  simp only [Int.cast_natCast] at e
  have c : (Q.fixed (m:ℤ)).plusCode (Q.fixed (o:ℤ)).negCode = scalar a q := by
    change (⟨m+0,0+o,m+o,⟨0,0,0⟩⟩ : Code) = ⟨m,o,m+o,⟨0,0,0⟩⟩
    simp
  rw [c] at e
  rw [constant,sub_eq_add_neg]
  exact e

lemma row_ok (D : Degree) (a n q : ℕ) :
    Good w x y z (row w a D n q) (rowValue (D.value x y z) a n q) := by
  induction n generalizing q with
  | zero => exact scalar_ok a q
  | succ n ih => exact (scalar_ok a q).add (shift_ok D (ih _))

lemma plane_ok (D E : Degree) (a n q : ℕ) :
    Good w x y z (plane w a D E n q) (planeValue (D.value x y z) (E.value x y z) a n q) := by
  induction n generalizing q with
  | zero => exact scalar_ok a q
  | succ n ih => exact (row_ok D a (n+1) q).add (shift_ok E (ih _))

theorem at_ok (D E F : Degree) (a n q : ℕ) :
    Good w x y z (atDegrees w a D E F n q)
      (eval (D.value x y z) (E.value x y z) (F.value x y z) a n q) := by
  induction n generalizing q with
  | zero => exact scalar_ok a q
  | succ n ih => exact (plane_ok D E a (n+1) q).add (shift_ok F (ih _))

theorem dense_ok (a n q : ℕ) : Good w x y z (dense w a n q) (eval x y z a n q) := by
  have h := at_ok (w:=w) (x:=x) (y:=y) (z:=z) ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩ a n q
  simp only [Degree.value,pow_one,pow_zero,one_mul,mul_one] at h
  exact h

theorem Packed.valid (s : Packed) (D E F : Degree) :
    (s.read w D E F).Valid w x y z (s.value (D.value x y z) (E.value x y z) (F.value x y z)) :=
  Q.ofGood (by decide : 0 < Nat.shiftLeft 1 168) (at_ok D E F _ _ _)

theorem Packed.validXYZ (s : Packed) :
    (s.readXYZ w).Valid w x y z (s.value x y z) :=
  Q.ofGood (by decide : 0 < Nat.shiftLeft 1 168) (dense_ok _ _ _)

lemma series_ok (w a n : ℕ) (qs : List ℕ) (x y z : ℝ) :
    ∃ v, Good w x y z (series w a n qs) v ∧ 0 ≤ v := by
  induction qs with
  | nil => exact ⟨0,Good.zero,le_rfl⟩
  | cons q qs ih =>
    obtain ⟨v,h,hv⟩ := ih
    have g := dense_ok (w:=w) (x:=x) (y:=y) (z:=z) a n q
    exact ⟨_,(g.mul g).add h,add_nonneg (mul_self_nonneg _) hv⟩

theorem positive {qs : List ℕ} (ok : test w a b n qs r = true) :
    Packed.Nonnegative ⟨2*n,b,r⟩ := by
  intro x y z
  obtain ⟨v,h,hv⟩ := series_ok w a n qs x y z
  have e := h.unique (dense_ok b (2*n) r) ok
  rw [e] at hv
  exact div_nonneg hv (Nat.cast_nonneg _)

#print axioms positive
#print axioms Packed.valid
#print axioms Packed.validXYZ
end D4.Credit.Triple.Squares
