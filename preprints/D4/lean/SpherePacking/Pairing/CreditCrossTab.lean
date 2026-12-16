import CreditScalarQ
import CreditSmoothTab
import CreditFoldMatchMixed
import CreditSpin

namespace D4.Credit.Triple.Charge
open Kernel.Fold Tab
open Spin.Sparse (table14)
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000

noncomputable def mixed (w : ℕ) (a b c : Degree) : Q :=
  ⟨Match.mixed w a b c,denom false true⟩

theorem mixed_checked : Q.same 512 (mixed 512 Xd Yd Zd) (crossTab.xyz 512) = true :=
  by decide +kernel

theorem mixed_valid
    (spin : Kernel.SpinLiteral.Match.mix = Kernel.expand Kernel.SpinMatch.raw false true) :
    crossTab.Represents (Kernel.cross Kernel.SpinMatch.bank table14) := by
  refine Tab.proves ?_ mixed_checked
  intro x y z
  have cm := Q.ofGood (denom_pos false true) (Match.mixed_ok 512 Xd Yd Zd x y z 1 1 1)
  simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at cm
  rw [mixed_eq spin] at cm
  exact cm

#print axioms mixed_valid
end D4.Credit.Triple.Charge
