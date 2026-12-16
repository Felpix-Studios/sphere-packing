import SievePairData

namespace D4.Quartet.CertII
open Seed
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 2048

def pairWide : Int := sievePartner% 592 "II"

theorem pairSignature : pairWide % 1000000007 = 437002245 := by decide +kernel

#print axioms pairSignature
end D4.Quartet.CertII
