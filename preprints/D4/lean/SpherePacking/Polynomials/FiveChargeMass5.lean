import FiveChargeMass4

namespace D4.Seed.FourthMass
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 2048

open Spectral
noncomputable def a5 : Nat := chebPass% 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 4 "0,1" a4
theorem checked5 : pass 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 4 cube a4 = a5 := by decide +kernel
#print axioms checked5
end D4.Seed.FourthMass
