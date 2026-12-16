import CreditCrossTab
import CreditFoldMatchSingle
import CreditFoldMatchDiag

namespace D4.Credit.Triple.Charge
open Kernel.Fold Tab D4.Pin.Charge
open Spin.Sparse (table14)
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000

noncomputable def line (w : ℕ) :=
  let x := Q.X w
  let dg : Q := ⟨Match.diag w Xd Yd Zd,denom false false⟩
  let sg : Q := ⟨Match.single w Xd Od Od,denom true true⟩
  let so : Q := ⟨Match.single w Od Od Od,denom true true⟩
  dg + price / (23:ℕ) + pivot x x 1 + harmonics x + harmonics 1 / (23:ℕ) +
    (mixed w Xd Od Xd + mixed w Xd Xd Od + Q.scale 2 (sg + so / (23:ℕ)))

noncomputable def edgeCost (x : ℝ) :=
  let bank := Kernel.SpinMatch.bank
  Kernel.diag bank table14 x + q/23 +
    Block.transverse Block.single pivotBank upper upper false false x x 1 +
    harmonic x + harmonic 1/23 +
    (Kernel.cross bank table14 x 1 x + Kernel.cross bank table14 x x 1 +
      2*(Kernel.self bank table14 x + Kernel.self bank table14 1/23))

theorem line_checked : Q.same 1024 (line 1024) (lineTab.xyz 1024) = true := by decide +kernel

theorem line_valid
    (hp : Kernel.SpinLiteral.Match.pair = Kernel.expand Kernel.SpinMatch.raw false false)
    (hm : Kernel.SpinLiteral.Match.mix = Kernel.expand Kernel.SpinMatch.raw false true)
    (hs : Kernel.SpinLiteral.Match.self = Kernel.expand Kernel.SpinMatch.raw true true) :
    lineTab.Represents (fun x _ _ => edgeCost x) := by
  refine Tab.proves ?_ line_checked
  intro x y z
  have dg := Q.ofGood (denom_pos false false) (Match.diag_ok 1024 Xd Yd Zd x y z 1 1 1)
  have sg := Q.ofGood (denom_pos true true) (Match.single_ok 1024 Xd Od Od x y z 1 1 1)
  have so := Q.ofGood (denom_pos true true) (Match.single_ok 1024 Od Od Od x y z 1 1 1)
  have m1 := Q.ofGood (denom_pos false true) (Match.mixed_ok 1024 Xd Od Xd x y z 1 1 1)
  have m2 := Q.ofGood (denom_pos false true) (Match.mixed_ok 1024 Xd Xd Od x y z 1 1 1)
  simp only [Degree.value,Xd,Yd,Zd,Od,pow_one,pow_zero,mul_one,one_mul] at dg sg so m1 m2
  rw [k2_eq hp] at dg
  rw [single_eq hs] at sg so
  rw [mixed_eq hm] at m1 m2
  have edge := (((dg.add (price_valid.div (by decide : 0 < 23))).add
    (pivot_valid Q.x_valid Q.x_valid Q.one_valid)).add
    (harmonics_valid Q.x_valid)).add ((harmonics_valid Q.one_valid).div (by decide : 0 < 23))
  have ex := (m1.add m2).add ((sg.add (so.div (by decide : 0 < 23))).scale 2)
  simp only [Nat.cast_ofNat] at edge ex
  exact edge.add ex

#print axioms line_valid
end D4.Credit.Triple.Charge
