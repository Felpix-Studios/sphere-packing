import CountSeedGood
import CreditDataG1
import FourCreditG1C0Positive
import FourCreditG1C1Positive
import FourCreditG1C2Positive
import FourCreditG1C3Positive
import FourCreditG1C4Positive
import FourCreditG1C5Positive
import FourCreditG1C6Positive
import FourCreditG1C7Positive
import FourCreditG1C8Positive
import FourCreditG1C9Positive
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G1
open D4.Seed
noncomputable section
def totalWord : ℤ := ((((↑(144:ℕ)*FourG1C0.y11) + (↑(9:ℕ)*FourG1C1.y12)) + ((↑(3:ℕ)*FourG1C2.y12) + ((↑(24:ℕ)*FourG1C3.y12) + (↑(16:ℕ)*FourG1C4.y12)))) + (((↑(8:ℕ)*FourG1C5.y8) + (↑(24:ℕ)*FourG1C6.y12)) + ((↑(36:ℕ)*FourG1C7.y12) + ((↑(108:ℕ)*FourG1C8.y12) + (↑(144:ℕ)*FourG1C9.y12)))))
theorem nonneg : Nonnegative 256 16 ((((144*4045696331417841408358214272383778376831107532053915852509004859179008) + (9*2489363472821875460311857155985373143684240594023000147625946914962276352)) + ((3*8002173649272401508649280354624736227769925862918087118597067912670871552) + ((24*880368893422190714670470204709542190074415226782697120547156456890171392) + (16*2955101696475433332013146772028843250857179312130335415430750765821460480)))) + (((8*6175929867427456937409910610715425484615818237119642195398783865454592000) + (24*1793227746121725742536150744183571664960202473774116407116995064055726080)) + ((36*447441814566300508208882263691874867408744076290592079208068064005324800) + ((108*137013845283865862405768778528626561454866252322177857057806498815541248) + (144*27452723860050924716603611014408602232676193103802028600805789007872000))))) totalWord :=
  (Nonnegative.add (Nonnegative.add (Nonnegative.add (Nonnegative.scale FourG1C0.positive_piece 144) (Nonnegative.scale FourG1C1.positive_piece 9)) (Nonnegative.add (Nonnegative.scale FourG1C2.positive_piece 3) (Nonnegative.add (Nonnegative.scale FourG1C3.positive_piece 24) (Nonnegative.scale FourG1C4.positive_piece 16)))) (Nonnegative.add (Nonnegative.add (Nonnegative.scale FourG1C5.positive_piece 8) (Nonnegative.scale FourG1C6.positive_piece 24)) (Nonnegative.add (Nonnegative.scale FourG1C7.positive_piece 36) (Nonnegative.add (Nonnegative.scale FourG1C8.positive_piece 108) (Nonnegative.scale FourG1C9.positive_piece 144)))))
theorem total_eq : totalWord = word := by decide +kernel
theorem pos (x y z u v r : ℝ) : 0 ≤ Six.Frac.atR x y z u v r coeff :=
  nonnegative_eval (p:=coeff) packed nonneg total_eq (by decide) (by decide) (by decide) x y z u v r
#print axioms total_eq
#print axioms pos
end
end D4.Pin.Charge.Quartet.G1
