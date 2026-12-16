import PaymentPass
import PaymentMassSumE6

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E6Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 4 1 E6.full
theorem rawOK : ((1:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 4 E6.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 4 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 raw (((1:ℕ):ℝ)*y.price E6.members) :=
  Rep.fund (K:=1) (w:=512) y E6.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end E6Base
end
end D4.Quartet.CertMass
