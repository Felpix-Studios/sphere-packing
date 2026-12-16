import WordFaceRawMass

namespace D4.Quartet.CertMass
set_option maxHeartbeats 90000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def faceWord : Int := symWord% 256 26959946667150639794667015087019630673637144422540572481103610249216 16 faceBase

theorem face_sum : Seed.Unsigned.sym 256 (2^224) 16 faceBase = faceWord := by
  decide +kernel

#print axioms face_sum
end D4.Quartet.CertMass
