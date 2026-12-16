import CountCornersCheck
import CountQTab
import CountQBasisSound
import CountPackedMass
import CreditFoldMassCommon
import RadialScalars
import SpinFold

/-! Evaluate each trial on the signed trivariate radix codes. The
spin expansion is the only input to this identity. -/
noncomputable section
namespace D4.Formula.Corners
open Credit.Triple Credit.Triple.Tab Radial MassData
set_option maxHeartbeats 4000000

def PairOK := Kernel.SpinLiteral.Mass.pair = Kernel.expand Kernel.SpinMass.raw false false

def rate (p : Q) : Bool → Bool → Q
  | false, false => Cube.bid0 p
  | true, false | false, true => Cube.bid1 p
  | true, true => Cube.bid2 p

def cross (p : Q) : Bool → Bool → Q
  | false, false => Q.const 1 2 - p
  | true, false | false, true =>
    (Q.const 2828427124746190097603378 4000000000000000000000000 - p) / (3:ℕ)
  | true, true => (Q.const 3 4 - p) / (9:ℕ)

def flagQ (i : Bool) : Q := if i then 1 else 0

def contract (w : ℕ) : Q :=
  ⟨Mass.common w Xd Yd Zd, Kernel.Fold.denom false false⟩

def leg (i j k : Bool) (w : ℕ) :=
  Q.transverse Block.double (if i then pivot₁ else pivot₀) 3 4 3 4 j k
    (Q.X w) (Q.Y w) (Q.Z w)

def projected (i j k : Bool) (w : ℕ) : Q :=
  Q.scale 22 ((1-flagQ i)*contract w + leg i j k w) + rate (Q.Z w) j k +
    (1+Q.Z w)*(multiplier i).read w Zd Xd Yd*cross (Q.Z w) j k

variable {w : ℕ} {x y z a : ℝ} {p : Q}

theorem rate_valid (h : p.Valid w x y z a) (i j : Bool) :
    (rate p i j).Valid w x y z (offer.price a i j) := by
  cases i <;> cases j
  · exact Cube.bid0_valid h
  · exact Cube.bid1_valid h
  · exact Cube.bid1_valid h
  · exact Cube.bid2_valid h

theorem cross_valid (h : p.Valid w x y z a) (i j : Bool) :
    (cross p i j).Valid w x y z (Bits.cross a i j) := by
  have f := (Q.const_valid 1 (by decide : 0 < 2)).sub h
  have g := ((Q.const_valid 2828427124746190097603378
    (by decide : 0 < 4000000000000000000000000)).sub h).div (by decide : 0 < 3)
  have r := ((Q.const_valid 3 (by decide : 0 < 4)).sub h).div (by decide : 0 < 9)
  push_cast at f g r
  have hi : Tilt.high / 4 =
      (2828427124746190097603378:ℝ)/4000000000000000000000000 := by
    norm_num [Tilt.high]
  cases i <;> cases j
  · exact f
  · simpa only [cross,Bits.cross,hi] using g
  · simpa only [cross,Bits.cross,hi] using g
  · exact r

theorem flag_valid (i : Bool) : (flagQ i).Valid w x y z (Bits.flag i) := by
  cases i
  · exact Q.zero_valid
  · exact Q.one_valid

theorem contract_valid (spin : PairOK) :
    (contract w).Valid w x y z (Kernel.common massBank Spin.Sparse.table14 x y z) := by
  have q := Q.ofGood (Kernel.Fold.denom_pos false false) (Mass.common_ok w Xd Yd Zd x y z 1 1 1)
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at q
  rw [Kernel.Fold.k3_eq spin] at q
  exact q

theorem leg_valid (i j k : Bool) :
    (leg i j k w).Valid w x y z
      (Block.transverse Block.double (if i then pivot₁ else pivot₀) (3/4) (3/4) j k x y z) := by
  have q := Q.transverse_valid (w:=w) (x:=x) (y:=y) (z:=z) Block.double
    (if i then pivot₁ else pivot₀) (cx:=3) (cy:=3) (by decide : 0 < 4) (by decide : 0 < 4)
    j k Q.x_valid Q.y_valid Q.z_valid
  simp only [Nat.cast_ofNat] at q
  exact q

theorem projected_valid (spin : PairOK) (i j k : Bool) (w : ℕ) (x y z : ℝ) :
    (projected i j k w).Valid w x y z (bill i j k x y z) := by
  have m := (multiplier i).valid (w:=w) (x:=x) (y:=y) (z:=z) Zd Xd Yd
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at m
  have q := (((Q.one_valid.sub (flag_valid (w:=w) (x:=x) (y:=y) (z:=z) i)).mul (contract_valid spin)).add
    (leg_valid i j k)).scale 22
  rw [Nat.cast_ofNat] at q
  exact (q.add (rate_valid Q.z_valid j k)).add
    (((Q.one_valid.add Q.z_valid).mul m).mul (cross_valid Q.z_valid j k))

#print axioms contract_valid
#print axioms projected_valid
end D4.Formula.Corners
