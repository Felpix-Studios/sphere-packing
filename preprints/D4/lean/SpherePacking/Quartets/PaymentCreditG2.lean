import PaymentCreditSums
import PaymentPlanStage
import PaymentProduct
namespace D4.Pin.Charge.Quartet.G2
open Seed Six Frac
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
noncomputable section

def factor : Plan := formPlan% "+ + x3 x3 x2 x2 1 x4 + x3 x2 x1 -2 x4 x1 x1 1 + x5 + x3 x2 x0 -2 + x4 x1 x0 -2 x5 x0 x0 1 x6 + + x3 x1 x0 2 x4 x2 x0 2 + x5 + x2 x1 2 x4 x3 2 x6 + + x0 x0 -1 + x1 x1 -1 x2 x2 -1 + + x3 x3 -1 x4 x4 -1 + x5 x5 -1 x6 x6 1"
def wide : ℤ := widenWord% 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 12 symmetricWord

theorem matchOK : Form.matchesWeight 20001 40000 0 1 1 .det4 64 factor = true := by decide +kernel
theorem widthOK : Unsigned.widen 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 6 12 symmetricWord = wide := by decide +kernel
theorem sizeOK : factor.mass = 24 := by decide +kernel

def paid : ℤ := productWord% 448 12 42404329554681223909999140017830044379859613525014854994918548831022874624 wide 4 "+ + x3 x3 x2 x2 1 x4 + x3 x2 x1 -2 x4 x1 x1 1 + x5 + x3 x2 x0 -2 + x4 x1 x0 -2 x5 x0 x0 1 x6 + + x3 x1 x0 2 x4 x2 x0 2 + x5 + x2 x1 2 x4 x3 2 x6 + + x0 x0 -1 + x1 x1 -1 x2 x2 -1 + + x3 x3 -1 x4 x4 -1 + x5 x5 -1 x6 x6 1"

theorem paidOK : Plan.product 448 6 12 42404329554681223909999140017830044379859613525014854994918548831022874624 wide factor 4 = paid := by decide +kernel

theorem term (x y z u v t : ℝ) :
    Rep 448 [x,y,z,u,v,t] 16 1017703909312349373839979360427921065116630724600356519878045171944548990976 paid
    ((1:ℝ) * atR x y z u v t (S4.Kind.weight .det4 20001 40000) *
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
end D4.Pin.Charge.Quartet.G2
