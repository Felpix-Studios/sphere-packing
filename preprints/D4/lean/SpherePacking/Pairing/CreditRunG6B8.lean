import CreditBasisD4B8
import CreditMatrixSet6G3Small
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G6.B8
open D4.Seed
noncomputable section
open D4.Credit.Basis.D4B8
def R : List Int := seedRows% 22 M3 V
theorem L0 : rangeOK (walkOK M3 22 V R) 0 16 = true := by decide +kernel
theorem L16 : rangeOK (walkOK M3 22 V R) 16 6 = true := by decide +kernel
def y0 : Int := seedEval% 256 4 4 P0 R
def e0 : Int := (S1.fixed 256 6 4 bias 4 (rvec 22 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 256 4 bias 22 R 4 P0 y0 :=
  (Run.source 256 4 bias 22 R 4 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Pin.Charge.Quartet.G6.B8
