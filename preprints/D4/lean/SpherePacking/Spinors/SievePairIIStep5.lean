import SievePairIIStep4

namespace D4.Quartet.CertII
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairA5 : Nat := affineTurn% 592 5300541194335152988749892502228755547482451690626856874364818603877859328 16 "-242577" "757423" 1000000 pairA4

theorem pairA5OK :
    Translate.turn 592 (3*2^240) 16 (-242577) 757423 1000000 pairA4 = pairA5 := by decide +kernel

#print axioms pairA5OK
end D4.Quartet.CertII
