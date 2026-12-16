import FiveTargetMass
import PaymentStage

namespace D4.Quartet.CertMass
open Seed
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

def liftTarget : ℤ := widenWord% 320 512 29642774844752946028434172162224104410437116074403984394101141506025761187823616 16 FourthMass.target

theorem liftTargetOK : Unsigned.widen 320 512 29642774844752946028434172162224104410437116074403984394101141506025761187823616 6 16 FourthMass.target = liftTarget := by
  decide +kernel

#print axioms liftTargetOK
end
end D4.Quartet.CertMass
