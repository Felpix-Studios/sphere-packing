import CreditFoldMassDiag
import RadialBalance

/-! The only spin input is the exact expansion of the mass pair. -/
namespace D4.Radial.Cube
open Credit.Triple
open Kernel.Fold

def pairQ : Q := ⟨Mass.diag 384 ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩,denom false false⟩
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem pair_checked : Q.same 384 pairQ (diagonalTab.read 384) = true := by decide +kernel

theorem diagonal
    (spin : Kernel.SpinLiteral.Mass.pair = Kernel.expand Kernel.SpinMass.raw false false) :
    Diagonal := by
  intro x y z
  have d := Q.ofGood (denom_pos false false)
    (Mass.diag_ok 384 ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩ x y z 1 1 1)
  simp only [Degree.value,pow_one,pow_zero,mul_one,one_mul] at d
  rw [k2_eq spin] at d
  exact Table.proves d pair_checked

#print axioms pair_checked
#print axioms diagonal
end D4.Radial.Cube
