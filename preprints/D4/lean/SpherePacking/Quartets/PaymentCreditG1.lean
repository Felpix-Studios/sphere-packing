import PaymentCreditSums
import PaymentPlanStage
import PaymentProduct
namespace D4.Pin.Charge.Quartet.G1
open Seed Six Frac
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
noncomputable section

def factor : Plan := formPlan% "1"
def wide : ℤ := widenWord% 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 16 symmetricWord

theorem matchOK : Form.matchesWeight 20001 40000 0 1 1 .one 64 factor = true := by decide +kernel
theorem widthOK : Unsigned.widen 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 6 16 symmetricWord = wide := by decide +kernel
theorem sizeOK : factor.mass = 1 := by decide +kernel

def paid : ℤ := productWord% 448 16 42404329554681223909999140017830044379859613525014854994918548831022874624 wide 0 "1"

theorem paidOK : Plan.product 448 6 16 42404329554681223909999140017830044379859613525014854994918548831022874624 wide factor 0 = paid := by decide +kernel

theorem term (x y z u v t : ℝ) :
    Rep 448 [x,y,z,u,v,t] 16 42404329554681223909999140017830044379859613525014854994918548831022874624 paid
    ((1:ℝ) * atR x y z u v t (S4.Kind.weight .one 20001 40000) *
      (24*coeff.d * atR x y z u v t (S4.sym4 coeff))) := by
  have A := Form.charge (w:=448) (i:=paid) matchOK (by decide) (Form.physical x y z u v t)
    (by rw [sizeOK]; decide) (symmetric x y z u v t) (by decide)
    (by rw [show 24 * 2 ^ 240 = 42404329554681223909999140017830044379859613525014854994918548831022874624 from by decide, widthOK]; exact paidOK)
  rw [sizeOK] at A
  norm_num only [Form.denominator,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    one_pow,mul_one,pow_zero] at A
  exact A
#print axioms paidOK
#print axioms term
end
end D4.Pin.Charge.Quartet.G1
