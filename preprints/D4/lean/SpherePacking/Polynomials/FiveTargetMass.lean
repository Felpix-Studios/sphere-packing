import FiveDataMass
import CountSeedMask

namespace D4.Seed.FourthMass
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 2048

theorem clip_eq : clip 320 264 6 16 target = target := by decide +kernel

#print axioms clip_eq
end D4.Seed.FourthMass
