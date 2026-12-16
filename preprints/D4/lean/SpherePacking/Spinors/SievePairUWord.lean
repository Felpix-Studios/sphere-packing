import SievePairUStep6

namespace D4.Quartet.CertU
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairWord : Int := affineEnd% 448 5300541194335152988749892502228755547482451690626856874364818603877859328 16 2000 pairA6

theorem pairEndOK :
    Translate.finish 448 (3*2^240) 16 2000 pairA6 = pairWord := by decide +kernel

theorem pairAffineOK :
    affine 448 (3*2^240) 16 (-497) 1503 2000 pairWide = pairWord :=
  Translate.chain pairA0OK pairA1OK pairA2OK pairA3OK pairA4OK pairA5OK pairA6OK pairEndOK

example : pairWord % 1000000007 = 762699214 := by decide +kernel

#print axioms pairEndOK
#print axioms pairAffineOK
end D4.Quartet.CertU
