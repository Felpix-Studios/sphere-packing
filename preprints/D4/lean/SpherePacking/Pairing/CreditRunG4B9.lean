import CreditBasisD6B9
import CreditMatrixSet4G4Small
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G4.B9
open D4.Seed
noncomputable section
open D4.Credit.Basis.D6B9
def R : List Int := seedRows% 72 M4 V
theorem L0 : rangeOK (walkOK M4 72 V R) 0 16 = true := by decide +kernel
theorem L16 : rangeOK (walkOK M4 72 V R) 16 16 = true := by decide +kernel
theorem L32 : rangeOK (walkOK M4 72 V R) 32 16 = true := by decide +kernel
theorem L48 : rangeOK (walkOK M4 72 V R) 48 16 = true := by decide +kernel
theorem L64 : rangeOK (walkOK M4 72 V R) 64 8 = true := by decide +kernel
def y0 : Int := seedEval% 256 6 6 P0 R
def e0 : Int := (S1.fixed 256 6 6 bias 6 (rvec 72 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 256 6 bias 72 R 6 P0 y0 :=
  (Run.source 256 6 bias 72 R 6 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Pin.Charge.Quartet.G4.B9
