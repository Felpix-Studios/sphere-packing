import FiveChargeMass5

namespace D4.Seed.FourthMass
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 2048

open Spectral
noncomputable def a6 : Nat := chebPass% 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 5 "0,1" a5
theorem checked6 : last 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 cube a5 = a6 := by decide +kernel
#print axioms checked6
end D4.Seed.FourthMass
