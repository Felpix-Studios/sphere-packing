import FiveDataMass
import CreditChebStage

namespace D4.Seed.FourthMass
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 2048

open Spectral
noncomputable def a0 : Nat := chebUnpin% 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 2 target
theorem checked0 : unpin 320 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 16 2 target = a0 := by decide +kernel
#print axioms checked0
end D4.Seed.FourthMass
