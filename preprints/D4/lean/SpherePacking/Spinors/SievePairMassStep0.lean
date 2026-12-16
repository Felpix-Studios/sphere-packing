import SievePairMassWide

namespace D4.Quartet.CertMass
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairA0 : Nat := affineStart% 320 5300541194335152988749892502228755547482451690626856874364818603877859328 16 8 pairWide

theorem pairA0OK : Translate.init 320 (3*2^240) 16 8 pairWide = pairA0 := by decide +kernel

#print axioms pairA0OK
end D4.Quartet.CertMass
