import CreditBasisD4B4
import CreditMatrixSet6G1Small
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G6.B4
open D4.Seed
noncomputable section
open D4.Credit.Basis.D4B4
def R : List Int := seedRows% 29 M1 V
theorem L0 : rangeOK (walkOK M1 29 V R) 0 16 = true := by decide +kernel
theorem L16 : rangeOK (walkOK M1 29 V R) 16 13 = true := by decide +kernel
def y0 : Int := seedEval% 256 4 4 P0 R
def e0 : Int := (S1.fixed 256 6 4 bias 4 (rvec 29 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 256 4 bias 29 R 4 P0 y0 :=
  (Run.source 256 4 bias 29 R 4 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Pin.Charge.Quartet.G6.B4
