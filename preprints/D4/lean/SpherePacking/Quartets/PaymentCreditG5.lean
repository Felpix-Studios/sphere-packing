import PaymentCreditSums
import PaymentPlanStage
import PaymentProduct
namespace D4.Pin.Charge.Quartet.G5
open Seed Six Frac
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
noncomputable section

def factor : Plan := formPlan% "+ + x2 x2 x1 x1 x0 x0 -8 x3 x3 + x1 x1 x0 x0 -8 x2 x2 + x0 x0 -8 x1 x1 -8 + x4 x4 + x1 x1 x0 x0 -8 + x2 x2 + x0 x0 -8 x1 x1 -8 x3 x3 + x0 x0 -8 + x1 x1 -8 x2 x2 -8 + x5 x5 + + x1 x1 x0 x0 -8 x2 x2 + x0 x0 -8 x1 x1 -8 + x3 x3 + x0 x0 -8 + x1 x1 -8 x2 x2 -8 x4 x4 + + x0 x0 -8 x1 x1 -8 + x2 x2 -8 x3 x3 -8 x6 + + x2 + x1 x1 x0 x0 -4 x2 x1 + x0 x0 -4 x1 x0 -4 x3 + x1 x1 x0 x0 -4 + x2 x2 + x0 x0 -4 x1 x1 -4 x3 + x1 + x0 x0 -4 x1 x0 -4 x2 + x0 x0 -4 + x1 x1 -4 x2 + x0 -4 x1 -4 + x4 + + x1 x1 x0 x0 -4 x2 x2 + x0 x0 -4 x1 x1 -4 + x3 x3 + x0 x0 -4 + x1 x1 -4 x2 x2 -4 x4 + x1 + x0 x0 -4 x1 x0 -4 + x2 + x0 x0 -4 + x1 x1 -4 x2 + x0 -4 x1 -4 x3 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 + x0 -4 + x1 -4 x2 -4 + x5 + + x1 x1 x0 x0 -4 x2 x2 + x0 x0 -4 x1 x1 -4 + x3 x3 + x0 x0 -4 + x1 x1 -4 x2 x2 -4 + x4 x4 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 x3 -4 x5 + + x1 + x0 x0 -4 x1 x0 -4 x2 + x0 x0 -4 + x1 x1 -4 x2 + x0 -4 x1 -4 + x3 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 + x0 -4 + x1 -4 x2 -4 x4 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 + x3 x3 -4 x4 + + x0 -4 x1 -4 + x2 -4 x3 -4 x6 + + x1 x1 x0 x0 16 + x2 + x1 + x0 x0 -2 x1 x0 -2 x2 + x0 x0 16 x1 + x0 -2 x1 16 x3 + x1 + x0 x0 -2 x1 x0 -2 + x2 + x0 x0 -2 + x1 x1 -2 x2 + x0 -2 x1 -2 x3 + x0 x0 16 + x1 + x0 -2 x1 16 x2 + x0 -2 + x1 -2 x2 16 + x4 + + x1 + x0 x0 -2 x1 x0 -2 x2 + x0 x0 -2 + x1 x1 -2 x2 + x0 -2 x1 -2 + x3 + + x0 x0 -2 x1 x1 -2 + x2 x2 -2 x3 + x0 -2 + x1 -2 x2 -2 x4 + + x0 x0 16 x1 + x0 -2 x1 16 + x2 + x0 -2 + x1 -2 x2 16 x3 + + x0 -2 x1 -2 + x2 -2 x3 16 + x5 + + x1 + x0 x0 -2 x1 x0 -2 x2 + x0 x0 -2 + x1 x1 -2 x2 + x0 -2 x1 -2 + x3 + + x0 x0 -2 x1 x1 -2 + x2 x2 -2 x3 + x0 -2 + x1 -2 x2 -2 + x4 + + x0 x0 -2 x1 x1 -2 + x2 x2 -2 + x3 x3 -2 x4 + + x0 -2 x1 -2 + x2 -2 x3 -2 x5 + + x0 x0 16 x1 + x0 -2 x1 16 + x2 + x0 -2 + x1 -2 x2 16 + x3 + + x0 -2 x1 -2 + x2 -2 x3 16 x4 + + x0 -2 x1 -2 + x2 -2 + x3 -2 x4 16 x6 + + x1 + x0 x0 8 x1 x0 8 + x2 + x0 x0 8 + x1 + x0 -1 x1 8 x2 + x0 8 x1 8 x3 + + x0 x0 8 x1 + x0 -1 x1 8 + x2 + x0 -1 + x1 -1 x2 8 x3 + x0 8 + x1 8 x2 8 + x4 + + x0 x0 8 x1 + x0 -1 x1 8 + x2 + x0 -1 + x1 -1 x2 8 + x3 + + x0 -1 x1 -1 + x2 -1 x3 8 x4 + + x0 8 x1 8 + x2 8 x3 8 + x5 + + x0 x0 8 + x1 + x0 -1 x1 8 x2 + x0 -1 + x1 -1 x2 8 + x3 + + x0 -1 x1 -1 + x2 -1 x3 8 + x4 + + x0 -1 x1 -1 + x2 -1 + x3 -1 x4 8 x5 + + x0 8 x1 8 + x2 8 + x3 8 x4 8 x6 + + x0 x0 -20 + x1 + x0 4 x1 -20 x2 + x0 4 + x1 4 x2 -20 + + x3 + + x0 4 x1 4 + x2 4 x3 -20 x4 + + x0 4 x1 4 + x2 4 + x3 4 x4 -20 + x5 + + x0 4 + x1 4 x2 4 + x3 4 + x4 4 x5 -20 x6 + + x0 -10 + x1 -10 x2 -10 + + x3 -10 x4 -10 + x5 -10 x6 20"
def wide : ℤ := widenWord% 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 10 symmetricWord

theorem matchOK : Form.matchesWeight 1 2 0 1 1 (.es 3) 64 factor = true := by decide +kernel
theorem widthOK : Unsigned.widen 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 6 10 symmetricWord = wide := by decide +kernel
theorem sizeOK : factor.mass = 1280 := by decide +kernel

def paid : ℤ := productWord% 448 10 42404329554681223909999140017830044379859613525014854994918548831022874624 wide 6 "+ + x2 x2 x1 x1 x0 x0 -8 x3 x3 + x1 x1 x0 x0 -8 x2 x2 + x0 x0 -8 x1 x1 -8 + x4 x4 + x1 x1 x0 x0 -8 + x2 x2 + x0 x0 -8 x1 x1 -8 x3 x3 + x0 x0 -8 + x1 x1 -8 x2 x2 -8 + x5 x5 + + x1 x1 x0 x0 -8 x2 x2 + x0 x0 -8 x1 x1 -8 + x3 x3 + x0 x0 -8 + x1 x1 -8 x2 x2 -8 x4 x4 + + x0 x0 -8 x1 x1 -8 + x2 x2 -8 x3 x3 -8 x6 + + x2 + x1 x1 x0 x0 -4 x2 x1 + x0 x0 -4 x1 x0 -4 x3 + x1 x1 x0 x0 -4 + x2 x2 + x0 x0 -4 x1 x1 -4 x3 + x1 + x0 x0 -4 x1 x0 -4 x2 + x0 x0 -4 + x1 x1 -4 x2 + x0 -4 x1 -4 + x4 + + x1 x1 x0 x0 -4 x2 x2 + x0 x0 -4 x1 x1 -4 + x3 x3 + x0 x0 -4 + x1 x1 -4 x2 x2 -4 x4 + x1 + x0 x0 -4 x1 x0 -4 + x2 + x0 x0 -4 + x1 x1 -4 x2 + x0 -4 x1 -4 x3 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 + x0 -4 + x1 -4 x2 -4 + x5 + + x1 x1 x0 x0 -4 x2 x2 + x0 x0 -4 x1 x1 -4 + x3 x3 + x0 x0 -4 + x1 x1 -4 x2 x2 -4 + x4 x4 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 x3 -4 x5 + + x1 + x0 x0 -4 x1 x0 -4 x2 + x0 x0 -4 + x1 x1 -4 x2 + x0 -4 x1 -4 + x3 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 + x0 -4 + x1 -4 x2 -4 x4 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 + x3 x3 -4 x4 + + x0 -4 x1 -4 + x2 -4 x3 -4 x6 + + x1 x1 x0 x0 16 + x2 + x1 + x0 x0 -2 x1 x0 -2 x2 + x0 x0 16 x1 + x0 -2 x1 16 x3 + x1 + x0 x0 -2 x1 x0 -2 + x2 + x0 x0 -2 + x1 x1 -2 x2 + x0 -2 x1 -2 x3 + x0 x0 16 + x1 + x0 -2 x1 16 x2 + x0 -2 + x1 -2 x2 16 + x4 + + x1 + x0 x0 -2 x1 x0 -2 x2 + x0 x0 -2 + x1 x1 -2 x2 + x0 -2 x1 -2 + x3 + + x0 x0 -2 x1 x1 -2 + x2 x2 -2 x3 + x0 -2 + x1 -2 x2 -2 x4 + + x0 x0 16 x1 + x0 -2 x1 16 + x2 + x0 -2 + x1 -2 x2 16 x3 + + x0 -2 x1 -2 + x2 -2 x3 16 + x5 + + x1 + x0 x0 -2 x1 x0 -2 x2 + x0 x0 -2 + x1 x1 -2 x2 + x0 -2 x1 -2 + x3 + + x0 x0 -2 x1 x1 -2 + x2 x2 -2 x3 + x0 -2 + x1 -2 x2 -2 + x4 + + x0 x0 -2 x1 x1 -2 + x2 x2 -2 + x3 x3 -2 x4 + + x0 -2 x1 -2 + x2 -2 x3 -2 x5 + + x0 x0 16 x1 + x0 -2 x1 16 + x2 + x0 -2 + x1 -2 x2 16 + x3 + + x0 -2 x1 -2 + x2 -2 x3 16 x4 + + x0 -2 x1 -2 + x2 -2 + x3 -2 x4 16 x6 + + x1 + x0 x0 8 x1 x0 8 + x2 + x0 x0 8 + x1 + x0 -1 x1 8 x2 + x0 8 x1 8 x3 + + x0 x0 8 x1 + x0 -1 x1 8 + x2 + x0 -1 + x1 -1 x2 8 x3 + x0 8 + x1 8 x2 8 + x4 + + x0 x0 8 x1 + x0 -1 x1 8 + x2 + x0 -1 + x1 -1 x2 8 + x3 + + x0 -1 x1 -1 + x2 -1 x3 8 x4 + + x0 8 x1 8 + x2 8 x3 8 + x5 + + x0 x0 8 + x1 + x0 -1 x1 8 x2 + x0 -1 + x1 -1 x2 8 + x3 + + x0 -1 x1 -1 + x2 -1 x3 8 + x4 + + x0 -1 x1 -1 + x2 -1 + x3 -1 x4 8 x5 + + x0 8 x1 8 + x2 8 + x3 8 x4 8 x6 + + x0 x0 -20 + x1 + x0 4 x1 -20 x2 + x0 4 + x1 4 x2 -20 + + x3 + + x0 4 x1 4 + x2 4 x3 -20 x4 + + x0 4 x1 4 + x2 4 + x3 4 x4 -20 + x5 + + x0 4 + x1 4 x2 4 + x3 4 + x4 4 x5 -20 x6 + + x0 -10 + x1 -10 x2 -10 + + x3 -10 x4 -10 + x5 -10 x6 20"

theorem paidOK : Plan.product 448 6 10 42404329554681223909999140017830044379859613525014854994918548831022874624 wide factor 6 = paid := by decide +kernel

theorem term (x y z u v t : ℝ) :
    Rep 448 [x,y,z,u,v,t] 16 54277541829991966604798899222822456806220305312019014393495742503709279518720 paid
    ((8:ℝ) * atR x y z u v t (S4.Kind.weight (.es 3) 1 2) *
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
end D4.Pin.Charge.Quartet.G5
