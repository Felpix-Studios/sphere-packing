import SievePairMassStep2

namespace D4.Quartet.CertMass
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairA3 : Nat := affineTurn% 320 5300541194335152988749892502228755547482451690626856874364818603877859328 16 "-1" "7" 8 pairA2

theorem pairA3OK :
    Translate.turn 320 (3*2^240) 16 (-1) 7 8 pairA2 = pairA3 := by decide +kernel

#print axioms pairA3OK
end D4.Quartet.CertMass
