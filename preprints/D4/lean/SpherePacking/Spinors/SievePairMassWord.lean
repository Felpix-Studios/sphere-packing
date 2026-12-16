import SievePairMassStep6

namespace D4.Quartet.CertMass
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairWord : Int := affineEnd% 320 5300541194335152988749892502228755547482451690626856874364818603877859328 16 8 pairA6

theorem pairEndOK :
    Translate.finish 320 (3*2^240) 16 8 pairA6 = pairWord := by decide +kernel

theorem pairAffineOK :
    affine 320 (3*2^240) 16 (-1) 7 8 pairWide = pairWord :=
  Translate.chain pairA0OK pairA1OK pairA2OK pairA3OK pairA4OK pairA5OK pairA6OK pairEndOK

example : pairWord % 1000000007 = 394347940 := by decide +kernel

#print axioms pairEndOK
#print axioms pairAffineOK
end D4.Quartet.CertMass
