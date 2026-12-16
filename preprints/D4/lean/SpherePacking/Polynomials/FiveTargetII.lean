import FiveDataII
import CountSeedMask

namespace D4.Seed.FourthII
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 2048

theorem clip_eq : clip 1088 994 6 16 target = target := by decide +kernel

#print axioms clip_eq
end D4.Seed.FourthII
