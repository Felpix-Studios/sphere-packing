import PaymentPass
import PaymentMassSumOne

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E0Base

def raw : ℤ := fundWord% 512 563650219865719974693475343229440886570163811737996768969749833167730166027506026431287759612344488727664394240 16 281474976710656 One.full
theorem rawOK : ((281474976710656:ℕ):ℤ) * Unsigned.widen 384 512 563650219865719974693475343229440886570163811737996768969749833167730166027506026431287759612344488727664394240 6 16 One.full = raw := by
  decide +kernel

theorem value (y : Point) :
    Rep 512 y.list 16 158653432509659663748459673927865049558817123911427492628315710865857389896714722998045410505531668363421890886005605993021440 raw (((281474976710656:ℕ):ℝ)*y.price One.members) :=
  Rep.fund (K:=281474976710656) (w:=512) y One.packed (by decide) rawOK

#print axioms rawOK
#print axioms value
end E0Base
end
end D4.Quartet.CertMass
