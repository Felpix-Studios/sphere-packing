import PaymentPass
import PaymentMassSumM4

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M4Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 4 4096 M4.full
theorem rawOK : ((4096:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 4 M4.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 4 230871130056998901634447500586778987139139097287883476570009531665502276004866468426255466337216302582851335880704 raw (((4096:ℕ):ℝ)*y.price M4.members) :=
  Rep.fund (K:=4096) (w:=512) y M4.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end M4Base
end
end D4.Quartet.CertMass
