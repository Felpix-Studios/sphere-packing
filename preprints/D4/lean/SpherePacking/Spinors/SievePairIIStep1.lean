import SievePairIIStep0

namespace D4.Quartet.CertII
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairA1 : Nat := affineTurn% 592 5300541194335152988749892502228755547482451690626856874364818603877859328 16 "-242577" "757423" 1000000 pairA0

theorem pairA1OK :
    Translate.turn 592 (3*2^240) 16 (-242577) 757423 1000000 pairA0 = pairA1 := by decide +kernel

#print axioms pairA1OK
end D4.Quartet.CertII
