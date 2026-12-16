import SievePairMassWord
import SievePairBase
import PaymentKMass

namespace D4.Quartet.CertMass
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

open Six Six.Frac Kernel.SpinLiteral

theorem pairWideOK : Unsigned.widen 256 320 (3*2^240) 6 16 Mass.partner = pairWide := by decide +kernel

example : Mass.partner % 1000000007 = 442976960 := by decide +kernel

theorem pairPacked (x y z u v t : ℝ) :
    Rep 320 ([x,y,z,u,v,t].map (Short.unit ((3:ℝ)/4))) 16
      (3*2^240*(4*4)^16*4^6) pairWord
      (((((2*4)^16*2029052025*2^191:ℕ):ℝ))*atR x y z u v t (Formula.kfour Mass.pair)) :=
  PairMap.certified 3 4 320 (by decide) (by decide) (by decide) (by decide +kernel)
    (Mass.disjoint x y z u v t) pairWideOK pairAffineOK

#print axioms pairWideOK
#print axioms pairPacked
end D4.Quartet.CertMass
