import PaymentPass
import PaymentMassSumE2

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E2Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 12 4294967296 E2.full
theorem rawOK : ((4294967296:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 12 E2.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 12 242085926070647680280242422375282363218409918077739704327874314675685714564078861996529251870012921697115922372445077504 raw (((4294967296:ℕ):ℝ)*y.price E2.members) :=
  Rep.fund (K:=4294967296) (w:=512) y E2.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end E2Base
end
end D4.Quartet.CertMass
