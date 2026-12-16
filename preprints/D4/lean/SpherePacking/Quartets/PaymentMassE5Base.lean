import PaymentPass
import PaymentMassSumE5

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E5Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 256 E5.full
theorem rawOK : ((256:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 6 E5.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 6 14429445628562431352152968786673686696196193580492717285625595729093892250304154276640966646076018911428208492544 raw (((256:ℕ):ℝ)*y.price E5.members) :=
  Rep.fund (K:=256) (w:=512) y E5.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end E5Base
end
end D4.Quartet.CertMass
