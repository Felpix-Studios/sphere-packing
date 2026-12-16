import PaymentPass
import PaymentMassSumE3

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E3Base

def raw : ℤ := fundWord% 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 10 16777216 E3.full
theorem rawOK : ((16777216:ℕ):ℤ) * Unsigned.widen 384 512 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 6 10 E3.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 10 945648148713467501094696962403446731321913742491170720030759041701897322515933054673942390117237975379359071767363584 raw (((16777216:ℕ):ℝ)*y.price E3.members) :=
  Rep.fund (K:=16777216) (w:=512) y E3.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end E3Base
end
end D4.Quartet.CertMass
