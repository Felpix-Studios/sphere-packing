import CreditBasisD5B3
import CreditMatrixSet10G1Small
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G10.B3
open D4.Seed
noncomputable section
open D4.Credit.Basis.D5B3
def R : List Int := seedRows% 40 M1 V
theorem L0 : rangeOK (walkOK M1 40 V R) 0 16 = true := by decide +kernel
theorem L16 : rangeOK (walkOK M1 40 V R) 16 16 = true := by decide +kernel
theorem L32 : rangeOK (walkOK M1 40 V R) 32 8 = true := by decide +kernel
def y0 : Int := seedEval% 256 5 5 P0 R
def e0 : Int := (S1.fixed 256 6 5 bias 5 (rvec 40 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 256 5 bias 40 R 5 P0 y0 :=
  (Run.source 256 5 bias 40 R 5 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Pin.Charge.Quartet.G10.B3
