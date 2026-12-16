import PaymentPass
import PaymentMassSumE4

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E4Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 8 65536 E4.full
theorem rawOK : ((65536:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 8 E4.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 8 3693938080911982426151160009388463794226225556606135625120152506648036416077863494820087461395460841325621374091264 raw (((65536:ℕ):ℝ)*y.price E4.members) :=
  Rep.fund (K:=65536) (w:=512) y E4.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end E4Base
end
end D4.Quartet.CertMass
