import CreditScalarQ
import CreditSmoothTab
import CreditFoldMatchCommon
import CreditSpin

namespace D4.Credit.Triple.Charge
open Kernel.Fold Tab D4.Pin.Charge
open Spin.Sparse (table14)

set_option maxHeartbeats 60000000
set_option maxRecDepth 60000

noncomputable def center (w : ℕ) :=
  let cm : Q := ⟨Match.common w Xd Yd Zd,denom false false⟩
  cm + pivot (Q.X w) (Q.Y w) (Q.Z w)

theorem center_checked : Q.same 768 (center 768) (centerTab.xyz 768) = true := by decide +kernel

theorem center_valid
    (spin : Kernel.SpinLiteral.Match.pair = Kernel.expand Kernel.SpinMatch.raw false false) :
    centerTab.Represents (fun x y z => Kernel.common Kernel.SpinMatch.bank table14 x y z +
      Block.transverse Block.single pivotBank upper upper false false x y z) := by
  refine Tab.proves ?_ center_checked
  intro x y z
  have cm := Q.ofGood (denom_pos false false) (Match.common_ok 768 Xd Yd Zd x y z 1 1 1)
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at cm
  rw [k3_eq spin] at cm
  exact cm.add (pivot_valid Q.x_valid Q.y_valid Q.z_valid)

#print axioms center_valid
end D4.Credit.Triple.Charge
