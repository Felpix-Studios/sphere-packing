import SievePairIIWord
import SievePairBase
import PaymentKII

namespace D4.Quartet.CertII
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

open Six Six.Frac Kernel.SpinLiteral

theorem pairWideOK : Unsigned.widen 256 592 (3*2^240) 6 16 II.partner = pairWide := by decide +kernel

example : II.partner % 1000000007 = 63661725 := by decide +kernel

theorem pairPacked (x y z u v t : ℝ) :
    Rep 592 ([x,y,z,u,v,t].map (Short.unit ((257423:ℝ)/500000))) 16
      (3*2^240*(4*500000)^16*4^6) pairWord
      (((((2*500000)^16*2029052025*2^191:ℕ):ℝ))*atR x y z u v t (Formula.kfour II.pair)) :=
  PairMap.certified 257423 500000 592 (by decide) (by decide) (by decide) (by decide +kernel)
    (II.disjoint x y z u v t) pairWideOK pairAffineOK

#print axioms pairWideOK
#print axioms pairPacked
end D4.Quartet.CertII
