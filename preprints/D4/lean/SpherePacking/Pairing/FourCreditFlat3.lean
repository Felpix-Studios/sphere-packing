import CountSeedGood
import CreditDataG3
import FourCreditG3C0Positive
import FourCreditG3C1Positive
import FourCreditG3C2Positive
import FourCreditG3C3Positive
import FourCreditG3C4Positive
import FourCreditG3C5Positive
import FourCreditG3C6Positive
import FourCreditG3C7Positive
import FourCreditG3C8Positive
import FourCreditG3C9Positive
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G3
open D4.Seed
noncomputable section
def totalWord : ℤ := ((((↑(144:ℕ)*FourG3C0.y2) + (↑(9:ℕ)*FourG3C1.y3)) + ((↑(3:ℕ)*FourG3C2.y3) + ((↑(24:ℕ)*FourG3C3.y3) + (↑(16:ℕ)*FourG3C4.y3)))) + (((↑(8:ℕ)*FourG3C5.y3) + (↑(24:ℕ)*FourG3C6.y3)) + ((↑(36:ℕ)*FourG3C7.y3) + ((↑(108:ℕ)*FourG3C8.y3) + (↑(144:ℕ)*FourG3C9.y3)))))
theorem nonneg : Nonnegative 256 14 ((((144*685655832338968748770811717607022677155852557119629000174517639708672) + (9*401147281498880907406432721388080591513188064480065418813090645246214144)) + ((3*1291023455967043073862842956192759862320757193755709642744112260952621056) + ((24*142244145693989051337793992119183219771623572597792950363074723194077184) + (16*555895940899727735066454139393188377209562554765457438781379493926797312)))) + (((8*1151601283123173040717897007867926013813808308875307790869906004941733888) + (24*331857422852060874405072871321798975743432637645900436084466537618997248)) + ((36*89189142719052256213864950987249562308572249585575740045682438387531776) + ((108*27040740940915111011336824073883196583431796753543181252394026952294400) + (144*6397721718864849091898520181782978763372877045583358508699391885312000))))) totalWord :=
  (Nonnegative.add (Nonnegative.add (Nonnegative.add (Nonnegative.scale FourG3C0.positive_piece 144) (Nonnegative.scale FourG3C1.positive_piece 9)) (Nonnegative.add (Nonnegative.scale FourG3C2.positive_piece 3) (Nonnegative.add (Nonnegative.scale FourG3C3.positive_piece 24) (Nonnegative.scale FourG3C4.positive_piece 16)))) (Nonnegative.add (Nonnegative.add (Nonnegative.scale FourG3C5.positive_piece 8) (Nonnegative.scale FourG3C6.positive_piece 24)) (Nonnegative.add (Nonnegative.scale FourG3C7.positive_piece 36) (Nonnegative.add (Nonnegative.scale FourG3C8.positive_piece 108) (Nonnegative.scale FourG3C9.positive_piece 144)))))
theorem total_eq : totalWord = word := by decide +kernel
theorem pos (x y z u v r : ℝ) : 0 ≤ Six.Frac.atR x y z u v r coeff :=
  nonnegative_eval (p:=coeff) packed nonneg total_eq (by decide) (by decide) (by decide) x y z u v r
#print axioms total_eq
#print axioms pos
end
end D4.Pin.Charge.Quartet.G3
