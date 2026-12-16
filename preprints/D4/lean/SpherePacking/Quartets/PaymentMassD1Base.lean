import PaymentPass
import PaymentMassSumDet

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace D1Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 12 68719476736 Det.full
theorem rawOK : ((68719476736:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 12 Det.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 12 3873374817130362884483878758004517811494558689243835269245989034810971433025261791944468029920206747153854757959121240064 raw (((68719476736:ℕ):ℝ)*y.price Det.members) :=
  Rep.fund (K:=68719476736) (w:=512) y Det.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end D1Base
end
end D4.Quartet.CertMass
