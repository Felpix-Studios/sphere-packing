import PaymentPass
import PaymentMassSumE1

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E1Base

def raw : ℤ := fundWord% 512 169095065959715992408042602968832265971049143521399030690924949950319049808251807929386327883703346618299318272 14 1099511627776 E1.full
theorem rawOK : ((1099511627776:ℕ):ℤ) * Unsigned.widen 384 512 169095065959715992408042602968832265971049143521399030690924949950319049808251807929386327883703346618299318272 6 14 E1.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 14 185921991222257418455226180384216854951738817083704092923807473670926628785212566013334465436169923863385028382037819523072 raw (((1099511627776:ℕ):ℝ)*y.price E1.members) :=
  Rep.fund (K:=1099511627776) (w:=512) y E1.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end E1Base
end
end D4.Quartet.CertMass
