import RadialTab
import WordSquareSound

/-! A table need not come from a trusted decoder. Each table has a polynomial
meaning independent of the width used to compare it with a given expression. -/
noncomputable section
namespace D4.Radial.Cube.Table
open Credit.Triple
open Credit.Triple.Squares

def stripValue (s : Table) (x : ℝ) (t : ℕ) :=
  rowValue x s.bits s.nx (s.pick (s.nx+1) t)

def layerValue (s : Table) (x y : ℝ) : ℕ → ℕ → ℝ
  | 0, t => s.stripValue x t
  | n+1, t => s.stripValue x t + y*s.layerValue x y n (s.tail (s.nx+1) t)

def sliceValue (s : Table) (x y : ℝ) (t : ℕ) := s.layerValue x y s.ny (s.pick s.area t)

def rawValue (s : Table) (x y z : ℝ) : ℕ → ℕ → ℝ
  | 0, t => s.sliceValue x y t
  | n+1, t => s.sliceValue x y t + z*s.rawValue x y z n (s.tail s.area t)

def value (s : Table) (x y z : ℝ) := s.rawValue x y z s.nz s.word / ((s.base+1:ℕ):ℝ)

variable {w : ℕ} {x y z : ℝ}

lemma strip_good (s : Table) (t : ℕ) :
    Good w x y z (s.strip w t) (s.stripValue x t) := by
  have h := row_ok (w:=w) (x:=x) (y:=y) (z:=z) ⟨1,0,0⟩ s.bits s.nx (s.pick (s.nx+1) t)
  simp only [Degree.value,pow_zero,pow_one,mul_one] at h
  exact h

lemma layer_good (s : Table) (n t : ℕ) :
    Good w x y z (s.layer w n t) (s.layerValue x y n t) := by
  induction n generalizing t with
  | zero => exact s.strip_good t
  | succ n ih =>
    have h := (s.strip_good t).add (shift_ok ⟨0,1,0⟩ (ih (s.tail (s.nx+1) t)))
    simp only [Degree.value,pow_zero,pow_one,mul_one,one_mul] at h
    exact h

lemma slice_good (s : Table) (t : ℕ) :
    Good w x y z (s.slice w t) (s.sliceValue x y t) :=
  s.layer_good _ _

lemma raw_good (s : Table) (n t : ℕ) :
    Good w x y z (s.raw w n t) (s.rawValue x y z n t) := by
  induction n generalizing t with
  | zero => exact s.slice_good t
  | succ n ih =>
    have h := (s.slice_good t).add (shift_ok ⟨0,0,1⟩ (ih (s.tail s.area t)))
    simp only [Degree.value,pow_zero,pow_one,mul_one,one_mul] at h
    exact h

theorem valid (s : Table) : (s.read w).Valid w x y z (s.value x y z) :=
  Q.ofGood (Nat.succ_pos _) (s.raw_good _ _)

theorem proves {s : Table} {p : Q} {v : ℝ}
    (h : p.Valid w x y z v) (test : Q.same w p (s.read w) = true) :
    s.value x y z = v := (h.unique s.valid test).symm

#print axioms proves
end D4.Radial.Cube.Table
