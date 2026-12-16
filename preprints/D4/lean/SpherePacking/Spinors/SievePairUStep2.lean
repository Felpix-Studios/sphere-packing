import SievePairUStep1

namespace D4.Quartet.CertU
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairA2 : Nat := affineTurn% 448 5300541194335152988749892502228755547482451690626856874364818603877859328 16 "-497" "1503" 2000 pairA1

theorem pairA2OK :
    Translate.turn 448 (3*2^240) 16 (-497) 1503 2000 pairA1 = pairA2 := by decide +kernel

#print axioms pairA2OK
end D4.Quartet.CertU
