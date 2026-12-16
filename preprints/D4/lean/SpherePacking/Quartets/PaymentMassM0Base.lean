import PaymentPass

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M0Base
def raw : ℤ := Int.ofNat 0
theorem value (y : Point) : Rep 512 y.list 16 0 raw (((281474976710656:ℕ):ℝ)*0) :=
  Rep.free 512 16 281474976710656 y
end M0Base
end
end D4.Quartet.CertMass
