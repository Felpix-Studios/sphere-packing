import FiveChargeMass0

namespace D4.Seed.FourthMass
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 2048

open Spectral
noncomputable def a1 : Nat := chebPass% 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 0 "0,1" a0
theorem checked1 : pass 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 0 cube a0 = a1 := by decide +kernel
#print axioms checked1
end D4.Seed.FourthMass
