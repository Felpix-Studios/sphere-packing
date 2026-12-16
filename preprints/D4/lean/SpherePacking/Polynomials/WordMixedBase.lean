import WordMixedCost
import CountQBasisSound
import CountSelector

/-! The charge at each marked endpoint is represented by one packed
polynomial. The auxiliary two squares are identical at both endpoints.
The endpoint proof never requires the sharper cap to hold at the
second endpoint before interpolation. -/
namespace D4.Credit.Triple.Mixed
open Tab

def Od : Degree := ⟨0,0,0⟩

structure Inputs where
  pq : Tab
  qq : Tab
  lo : Tab
  hi : Tab
  free : Block.Bank
  mult : Squares.Packed
  b₀ : Q
  b₁ : Q
  eta : Q
  zeta : Q
  rate : ℕ → Q
  mix : ℕ → Q
  single : ℕ → Q
  fixed : ℕ → Q

namespace Inputs
variable {w : ℕ} {x y z : ℝ} {u : Block.Draw} {L : Kernel.Bank} {T : Spin.Table}
  {V : ℝ → ℝ} {A B : ℝ} {s : Inputs}

structure Valid (s : Inputs) (u : Block.Draw) (L : Kernel.Bank) (T : Spin.Table)
    (V : ℝ → ℝ) (A B : ℝ) : Prop where
  pq : s.pq.Represents (u.pivot false true)
  qq : s.qq.Represents (u.pivot true true)
  lo : s.lo.Represents (u.aux u.outer₀)
  hi : s.hi.Represents (u.aux u.outer₁)
  free : s.free = u.free
  mult : s.mult.Nonnegative
  b₀ : ∀ w x y z, s.b₀.Valid w x y z u.b₀
  b₁ : ∀ w x y z, s.b₁.Valid w x y z u.b₁
  eta : ∀ w x y z, s.eta.Valid w x y z A
  zeta : ∀ w x y z, s.zeta.Valid w x y z B
  rate : ∀ w x y z, (s.rate w).Valid w x y z (V x)
  mix : ∀ w x y z, (s.mix w).Valid w x y z (Kernel.cross L T x y z)
  single : ∀ w x y z, (s.single w).Valid w x y z (Kernel.self L T x)
  fixed : ∀ w x y z, (s.fixed w).Valid w x y z (Kernel.self L T 1)

def pair (s : Inputs) (w : ℕ) : Q :=
  s.zeta - (s.qq.read w Yd Zd Xd + Q.global s.free true true (Q.X w)/(24:ℕ) +
    s.single w/(12:ℕ))

theorem Valid.pair (h : s.Valid u L T V A B) (w : ℕ) (x y z : ℝ) :
    (s.pair w).Valid w x y z (B - u.doubleMixed (Kernel.self L T x) x y z) := by
  have f := h.qq.read (w:=w) (x:=x) (y:=y) (z:=z) Yd Zd Xd
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at f
  have g := (Q.global_valid s.free true true (Q.x_valid (w:=w) (x:=x) (y:=y) (z:=z))).div
    (by decide : 0 < 24)
  have j := (h.single w x y z).div (by decide : 0 < 12)
  rw [Nat.cast_ofNat] at g j
  have e := (h.zeta w x y z).sub ((f.add g).add j)
  unfold Block.Draw.doubleMixed
  rw [← h.free]
  exact e

def mark (s : Inputs) (w : ℕ) (cap : Q) : Q :=
  (1+Q.Y w)*(cap-Q.Y w)*s.mult.readXYZ w +
  (1+Q.Z w)*(cap-Q.Z w)*s.mult.read w Xd Zd Yd

theorem mark_valid (s : Inputs) {p : Q} {c : ℝ} (h : p.Valid w x y z c) :
    (s.mark w p).Valid w x y z ((1+y)*(c-y)*s.mult.value x y z +
      (1+z)*(c-z)*s.mult.value x z y) := by
  have k := s.mult.valid (w:=w) (x:=x) (y:=y) (z:=z) Xd Zd Yd
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at k
  exact (((Q.one_valid.add Q.y_valid).mul (h.sub Q.y_valid)).mul s.mult.validXYZ).add
    (((Q.one_valid.add Q.z_valid).mul (h.sub Q.z_valid)).mul k)

def shared (s : Inputs) (w : ℕ) : Q :=
  s.pq.xyz w + s.pq.read w Xd Zd Yd +
    (Q.global s.free false true (Q.Y w) + Q.global s.free false true (Q.Z w))/(23:ℕ) + s.mix w

theorem Valid.shared (h : s.Valid u L T V A B) (w : ℕ) (x y z : ℝ) :
    (s.shared w).Valid w x y z (u.pivot false true x y z + u.pivot false true x z y +
      (Block.global u.free false true y + Block.global u.free false true z)/23 +
      Kernel.cross L T x y z) := by
  have f := h.pq.read (w:=w) (x:=x) (y:=y) (z:=z) Xd Zd Yd
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at f
  have g := ((Q.global_valid s.free false true (Q.y_valid (w:=w) (x:=x) (y:=y) (z:=z))).add
    (Q.global_valid s.free false true Q.z_valid)).div (by decide : 0 < 23)
  rw [Nat.cast_ofNat] at g
  rw [← h.free]
  exact ((h.pq.xyz.add f).add g).add (h.mix w x y z)

def outer (p : Tab) (w : ℕ) : Q :=
  p.read w Yd Zd Xd + p.read w Yd Yd Od/(46:ℕ) + p.read w Zd Zd Od/(46:ℕ)

lemma outer_valid {p : Tab} {f : D4.Tuple.Face} (h : p.Represents f)
    (w : ℕ) (x y z : ℝ) :
    (outer p w).Valid w x y z (f y z x + f y y 1/46 + f z z 1/46) := by
  have e := ((h.read (w:=w) (x:=x) (y:=y) (z:=z) Yd Zd Xd).add
    ((h.read Yd Yd Od).div (by decide : 0 < 46))).add
      ((h.read Zd Zd Od).div (by decide : 0 < 46))
  simp only [Degree.value,Xd,Yd,Zd,Od,pow_one,pow_zero,mul_one,one_mul,Nat.cast_ofNat] at e
  exact e

def bonus (s : Inputs) (w : ℕ) : Q :=
  s.qq.read w Yd Yd Od/(46:ℕ) + s.qq.read w Zd Zd Od/(46:ℕ) +
    Q.global s.free true true 1/(552:ℕ) + s.fixed w/(276:ℕ)

theorem Valid.bonus (h : s.Valid u L T V A B) (w : ℕ) (x y z : ℝ) :
    (s.bonus w).Valid w x y z (u.pivot true true y y 1/46 + u.pivot true true z z 1/46 +
      Block.global u.free true true 1/552 + Kernel.self L T 1/276) := by
  have m := (((((h.qq.read (w:=w) (x:=x) (y:=y) (z:=z) Yd Yd Od).div
      (by decide : 0 < 46)).add ((h.qq.read Zd Zd Od).div (by decide : 0 < 46))).add
    ((Q.global_valid s.free true true Q.one_valid).div (by decide : 0 < 552))).add
      ((h.fixed w x y z).div (by decide : 0 < 276)))
  simp only [Degree.value,Yd,Zd,Od,pow_one,pow_zero,mul_one,one_mul,Nat.cast_ofNat] at m
  rw [← h.free]
  exact m

def left (s : Inputs) (w : ℕ) : Q :=
  s.eta - (s.shared w + outer s.lo w + s.mark w s.b₀)
def right (s : Inputs) (w : ℕ) : Q :=
  s.eta + s.rate w - (s.shared w + outer s.hi w + s.bonus w + s.mark w s.b₁)

theorem Valid.left (h : s.Valid u L T V A B) (w : ℕ) (x y z : ℝ) :
    (s.left w).Valid w x y z (A - (u.mixed (Kernel.cross L T x y z)
      (Kernel.self L T 1) x y z 0 + u.markSlack y z (s.mult.value x y z)
        (s.mult.value x z y) 0)) := by
  have m := (h.eta w x y z).sub (((h.shared w x y z).add
    (outer_valid h.lo w x y z)).add (s.mark_valid (h.b₀ w x y z)))
  convert m using 1
  · rfl
  · unfold Block.Draw.mixed Block.Draw.blend Block.Draw.markSlack Block.Draw.bound
    ring

theorem Valid.right (h : s.Valid u L T V A B) (w : ℕ) (x y z : ℝ) :
    (s.right w).Valid w x y z (A + V x - (u.mixed (Kernel.cross L T x y z)
      (Kernel.self L T 1) x y z 1 + u.markSlack y z (s.mult.value x y z)
        (s.mult.value x z y) 1)) := by
  have m := ((h.eta w x y z).add (h.rate w x y z)).sub ((((h.shared w x y z).add
    (outer_valid h.hi w x y z)).add (h.bonus w x y z)).add (s.mark_valid (h.b₁ w x y z)))
  convert m using 1
  · rfl
  · unfold Block.Draw.mixed Block.Draw.blend Block.Draw.markSlack Block.Draw.bound
    ring

#print axioms Valid.left
#print axioms Valid.right
#print axioms Valid.pair
end Inputs
end D4.Credit.Triple.Mixed
