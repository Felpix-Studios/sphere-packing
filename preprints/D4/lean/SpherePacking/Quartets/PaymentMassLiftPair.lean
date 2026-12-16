import SievePairMass
import PaymentStage

namespace D4.Quartet.CertMass
open Seed
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

def liftPair : ℤ := widenWord% 320 512 400497569235170640449066569906791021488007097941872394365070301466666198583870103129305391300608 16 pairWord

theorem liftPairOK : Unsigned.widen 320 512 400497569235170640449066569906791021488007097941872394365070301466666198583870103129305391300608 6 16 pairWord = liftPair := by
  decide +kernel

#print axioms liftPairOK
end
end D4.Quartet.CertMass
