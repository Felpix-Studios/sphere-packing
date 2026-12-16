import WordSquareSound
import CountPureSigns

/-! Compact rational trivariate polynomials for intermediate identities.
Each comparison uses a checked degree and size bound. Each proposed
intermediate denominator is one more than the stored natural number. -/
namespace D4.Credit.Triple

structure Tab where
  k : ℕ
  a : ℕ
  r : ℕ
  base : ℕ

namespace Tab
def read (s : Tab) (w : ℕ) (i j k : Degree) : Q :=
  ⟨Squares.atDegrees w s.a i j k s.k s.r, s.base+1⟩

def Xd : Degree := ⟨1,0,0⟩
def Yd : Degree := ⟨0,1,0⟩
def Zd : Degree := ⟨0,0,1⟩

def xyz (s : Tab) (w : ℕ) := s.read w Xd Yd Zd

def cycle (s : Tab) (w : ℕ) :=
  s.xyz w + s.read w Zd Xd Yd + s.read w Yd Zd Xd

def mean (s : Tab) (w : ℕ) :=
  ((s.xyz w + s.read w Yd Xd Zd) / (2:ℕ) +
   (s.read w Xd Zd Yd + s.read w Zd Xd Yd) / (2:ℕ) +
   (s.read w Yd Zd Xd + s.read w Zd Yd Xd) / (2:ℕ)) / (3:ℕ)

def expr (line face : Tab) (w : ℕ) :=
  line.cycle w + Q.scale 462 (face.mean w)

noncomputable section
def val (s : Tab) (x y z : ℝ) : ℝ :=
  Squares.eval x y z s.a s.k s.r / ((s.base+1 : ℕ):ℝ)

def Represents (s : Tab) (f : D4.Tuple.Face) := ∀ x y z, s.val x y z = f x y z

def piece (p : D4.Tuple.Profile) (x y z : ℝ) := 22 * p.center x y z + p.line x

variable {x y z : ℝ} {w : ℕ} {s line face : Tab} {f : D4.Tuple.Face}

theorem read_valid (s : Tab) (i j k : Degree) :
    (s.read w i j k).Valid w x y z
      (s.val (i.value x y z) (j.value x y z) (k.value x y z)) :=
  Q.ofGood (Nat.succ_pos _) (Squares.at_ok i j k _ _ _)

theorem xyz_valid (s : Tab) : (s.xyz w).Valid w x y z (s.val x y z) :=
  Q.ofGood (Nat.succ_pos _) (Squares.dense_ok _ _ _)

theorem proves {a : Q} (h : ∀ x y z, a.Valid w x y z (f x y z))
    (ok : Q.same w a (s.xyz w) = true) : s.Represents f :=
  fun x y z => ((h x y z).unique (s.xyz_valid) ok).symm

theorem Represents.read (h : s.Represents f) (i j k : Degree) :
    (s.read w i j k).Valid w x y z
      (f (i.value x y z) (j.value x y z) (k.value x y z)) := by
  rw [← h]
  exact s.read_valid i j k

theorem Represents.xyz (h : s.Represents f) :
    (s.xyz w).Valid w x y z (f x y z) := by
  rw [← h]
  exact s.xyz_valid

theorem Represents.cycle (h : s.Represents f) :
    (s.cycle w).Valid w x y z (f x y z + f z x y + f y z x) := by
  have r := ((h.xyz (w:=w) (x:=x) (y:=y) (z:=z)).add (h.read Zd Xd Yd)).add (h.read Yd Zd Xd)
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at r
  exact r

theorem Represents.mean (h : s.Represents f) :
    (s.mean w).Valid w x y z (D4.Tuple.mean f x y z) := by
  have r := (((((h.xyz (w:=w) (x:=x) (y:=y) (z:=z)).add
    (h.read Yd Xd Zd)).div (by decide : 0 < 2)).add
    (((h.read Xd Zd Yd).add (h.read Zd Xd Yd)).div (by decide : 0 < 2))).add
    (((h.read Yd Zd Xd).add (h.read Zd Yd Xd)).div (by decide : 0 < 2))).div (by decide : 0 < 3)
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul,Nat.cast_ofNat] at r
  exact r

theorem expr_valid {p : D4.Tuple.Profile}
    (l : line.Represents (piece p)) (f₀ : face.Represents f) :
    (expr line face w).Valid w x y z (p.expr f x y z) := by
  have s := (l.cycle (w:=w) (x:=x) (y:=y) (z:=z)).add (f₀.mean.scale 462)
  rw [Nat.cast_ofNat] at s
  rw [show p.expr f x y z = piece p x y z + piece p z x y + piece p y z x +
    462 * D4.Tuple.mean f x y z by unfold piece D4.Tuple.Profile.expr; ring]
  exact s

#print axioms proves
#print axioms expr_valid
end
end Tab
end D4.Credit.Triple
