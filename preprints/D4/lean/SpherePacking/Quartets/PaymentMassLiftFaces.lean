import WordFaceMass
import PaymentStage

namespace D4.Quartet.CertMass
open Seed
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

def liftFaces : ℤ := widenWord% 256 512 1725436586697640946858688965569256363112777243042596638790631055949824 16 faceWord

theorem liftFacesOK : Unsigned.widen 256 512 1725436586697640946858688965569256363112777243042596638790631055949824 6 16 faceWord = liftFaces := by
  decide +kernel

#print axioms liftFacesOK
end
end D4.Quartet.CertMass
