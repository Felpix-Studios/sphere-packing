import SievePairIIWide

namespace D4.Quartet.CertII
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairA0 : Nat := affineStart% 592 5300541194335152988749892502228755547482451690626856874364818603877859328 16 1000000 pairWide

theorem pairA0OK : Translate.init 592 (3*2^240) 16 1000000 pairWide = pairA0 := by decide +kernel

#print axioms pairA0OK
end D4.Quartet.CertII
