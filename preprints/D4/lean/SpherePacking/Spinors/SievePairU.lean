import SievePairUWord
import SievePairBase
import PaymentKU

namespace D4.Quartet.CertU
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

open Six Six.Frac Kernel.SpinLiteral

theorem pairWideOK : Unsigned.widen 256 448 (3*2^240) 6 16 U.partner = pairWide := by decide +kernel

example : U.partner % 1000000007 = 197348028 := by decide +kernel

theorem pairPacked (x y z u v t : ℝ) :
    Rep 448 ([x,y,z,u,v,t].map (Short.unit ((503:ℝ)/1000))) 16
      (3*2^240*(4*1000)^16*4^6) pairWord
      (((((2*1000)^16*2029052025*2^191:ℕ):ℝ))*atR x y z u v t (Formula.kfour U.pair)) :=
  PairMap.certified 503 1000 448 (by decide) (by decide) (by decide) (by decide +kernel)
    (U.disjoint x y z u v t) pairWideOK pairAffineOK

#print axioms pairWideOK
#print axioms pairPacked
end D4.Quartet.CertU
