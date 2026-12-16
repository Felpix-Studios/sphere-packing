import PaymentPair
import PaymentPartnerStage
import SieveSpinMatch

namespace D4.Kernel.SpinLiteral.Match
open Seed Six Six.Frac Kernel.Fold
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def partner : ℤ := partnerWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 16 word

theorem partnerOK : Unsigned.partners 256 (2^240) 16 word = partner := by decide +kernel

theorem disjoint (x y z u v t : ℝ) :
    Rep 256 [x,y,z,u,v,t] 16 (3 * 2^240) partner
      (((denom false false:ℕ):ℝ)/2 * atR x y z u v t (Formula.kfour pair)) :=
  Unsigned.kfour_rep (by decide) packed partnerOK x y z u v t

#print axioms partnerOK
#print axioms disjoint
end D4.Kernel.SpinLiteral.Match
