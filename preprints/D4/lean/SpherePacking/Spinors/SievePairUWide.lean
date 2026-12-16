import SievePairData

namespace D4.Quartet.CertU
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairWide : Int := sievePartner% 448 "U"

theorem pairSignature : pairWide % 1000000007 = 197404312 := by decide +kernel

#print axioms pairSignature
end D4.Quartet.CertU
