import PaymentMassTotal
import PaymentAffine

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

abbrev paymentWord := gross

theorem aligned : Relates 3 4 1 8 7 (0) 1 1 56 := by
  constructor <;> decide

theorem paymentPacked (x : Point) :
    Rep 512 (x.list.map (Short.unit (((3:ℕ):ℝ)/(4:ℕ)))) 16 40890927317055103400077235011917216841246718097498343023327885819779403661923674660399713737038356063008323595108390487336157184 paymentWord
      (((220175867135046865114638805949000346316470238960154987878808528581144596104494541574721781098572065909243904:ℕ):ℝ) * (account.total 3 4 x (x.image 1 8 7) / (24*(2:ℝ)^304))) := by
  exact Rep.just_scale (x:=x) (H:=281474976710656) aligned (grossPacked x)

#print axioms aligned
#print axioms paymentPacked
end
end D4.Quartet.CertMass
