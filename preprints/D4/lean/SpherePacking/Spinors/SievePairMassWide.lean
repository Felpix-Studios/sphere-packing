import SievePairData

namespace D4.Quartet.CertMass
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairWide : Int := sievePartner% 320 "Mass"

theorem pairSignature : pairWide % 1000000007 = 655277640 := by decide +kernel

#print axioms pairSignature
end D4.Quartet.CertMass
