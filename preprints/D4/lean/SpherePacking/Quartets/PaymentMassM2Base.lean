import PaymentPass
import PaymentMassSumM2

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M2Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 10 1073741824 M2.full
theorem rawOK : ((1073741824:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 10 M2.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 10 60521481517661920070060605593820590804602479519434926081968578668921428641019715499132312967503230424278980593111269376 raw (((1073741824:ℕ):ℝ)*y.price M2.members) :=
  Rep.fund (K:=1073741824) (w:=512) y M2.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end M2Base
end
end D4.Quartet.CertMass
