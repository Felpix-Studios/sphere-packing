import PaymentCreditSums
import PaymentPlanStage
import PaymentProduct
namespace D4.Pin.Charge.Quartet.G10
open Seed Six Frac
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
noncomputable section

def factor : Plan := formPlan% "+ x4 x3 x2 x1 x0 x0 4 + x5 + x3 x2 x1 x1 x0 4 + x4 + x2 x2 x1 x0 4 + x3 x3 x1 x0 4 x4 x3 x2 x0 4 x5 x4 x3 x2 x1 4 x6 + + x3 + x1 + x0 x0 x0 -2 x1 x1 x0 -2 + x2 x2 x1 x0 -4 x3 x3 x1 x0 -2 x4 + x2 + x0 x0 x0 -2 + x1 x1 x0 -4 x2 x2 x0 -2 + x3 x3 x2 x0 -4 x4 + x3 x1 x0 -4 x4 x2 x0 -2 + x5 + + x2 + x1 + x0 x0 -4 x1 x1 -2 x2 x2 x1 -2 x3 x3 x2 x1 -4 + x4 + x3 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 x3 -2 x4 + x2 x1 -4 x4 x3 -2 x5 + x3 x1 x0 -4 + x4 x2 x0 -4 x5 + x2 x1 -2 x4 x3 -2 x6 + + x0 x0 x0 x0 1 + x1 x1 + x0 x0 3 x1 x1 1 x2 x2 + x0 x0 3 + x1 x1 3 x2 x2 1 + + x3 x3 + + x0 x0 3 x1 x1 3 + x2 x2 4 x3 x3 1 x4 x4 + + x0 x0 3 x1 x1 4 + x2 x2 3 + x3 x3 3 x4 x4 1 + x5 x5 + + x0 x0 4 + x1 x1 3 x2 x2 3 + x3 x3 3 + x4 x4 3 x5 x5 1 x6 + + x3 x1 x0 6 x4 x2 x0 6 + x5 + x2 x1 6 x4 x3 6 x6 + + x0 x0 -6 + x1 x1 -6 x2 x2 -6 + + x3 x3 -6 x4 x4 -6 + x5 x5 -6 x6 x6 6"
def wide : ℤ := widenWord% 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 10 symmetricWord

theorem matchOK : Form.matchesWeight 20001 40000 0 1 1 (.em 2) 64 factor = true := by decide +kernel
theorem widthOK : Unsigned.widen 256 448 42404329554681223909999140017830044379859613525014854994918548831022874624 6 10 symmetricWord = wide := by decide +kernel
theorem sizeOK : factor.mass = 216 := by decide +kernel

def paid : ℤ := productWord% 448 10 42404329554681223909999140017830044379859613525014854994918548831022874624 wide 6 "+ x4 x3 x2 x1 x0 x0 4 + x5 + x3 x2 x1 x1 x0 4 + x4 + x2 x2 x1 x0 4 + x3 x3 x1 x0 4 x4 x3 x2 x0 4 x5 x4 x3 x2 x1 4 x6 + + x3 + x1 + x0 x0 x0 -2 x1 x1 x0 -2 + x2 x2 x1 x0 -4 x3 x3 x1 x0 -2 x4 + x2 + x0 x0 x0 -2 + x1 x1 x0 -4 x2 x2 x0 -2 + x3 x3 x2 x0 -4 x4 + x3 x1 x0 -4 x4 x2 x0 -2 + x5 + + x2 + x1 + x0 x0 -4 x1 x1 -2 x2 x2 x1 -2 x3 x3 x2 x1 -4 + x4 + x3 + + x0 x0 -4 x1 x1 -4 + x2 x2 -4 x3 x3 -2 x4 + x2 x1 -4 x4 x3 -2 x5 + x3 x1 x0 -4 + x4 x2 x0 -4 x5 + x2 x1 -2 x4 x3 -2 x6 + + x0 x0 x0 x0 1 + x1 x1 + x0 x0 3 x1 x1 1 x2 x2 + x0 x0 3 + x1 x1 3 x2 x2 1 + + x3 x3 + + x0 x0 3 x1 x1 3 + x2 x2 4 x3 x3 1 x4 x4 + + x0 x0 3 x1 x1 4 + x2 x2 3 + x3 x3 3 x4 x4 1 + x5 x5 + + x0 x0 4 + x1 x1 3 x2 x2 3 + x3 x3 3 + x4 x4 3 x5 x5 1 x6 + + x3 x1 x0 6 x4 x2 x0 6 + x5 + x2 x1 6 x4 x3 6 x6 + + x0 x0 -6 + x1 x1 -6 x2 x2 -6 + + x3 x3 -6 x4 x4 -6 + x5 x5 -6 x6 x6 6"

theorem paidOK : Plan.product 448 6 10 42404329554681223909999140017830044379859613525014854994918548831022874624 wide factor 6 = paid := by decide +kernel

theorem term (x y z u v t : ℝ) :
    Rep 448 [x,y,z,u,v,t] 16 9159335183811144364559814243851289586049676521403208678902406547500940918784 paid
    ((1:ℝ) * atR x y z u v t (S4.Kind.weight (.em 2) 20001 40000) *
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
end D4.Pin.Charge.Quartet.G10
