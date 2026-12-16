import WordFaceSumMass
import WordFaceSound

namespace D4.Quartet.CertMass
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem cells_checked :
    Kernel.SpinLiteral.decode 232 faceCells = (Face.raise Formula.Data.faceMassRaw).p := by
  decide +kernel

theorem facePacked (x y z u v w : ℝ) :
    Seed.Rep 256 ([x,y,z,u,v,w].map (Short.unit ((3:ℝ)/4))) 16 (2^230)
      faceWord ((6*2^192:ℝ)*Six.Frac.atR x y z u v w (Formula.faces Formula.Data.faceMass)) := by
  have h := Face.packed (p:=Formula.Data.faceMassRaw) (d:=4) (c:=3)
    (by decide) rfl cells_checked base_checked face_sum x y z u v w
  simp only [Nat.cast_ofNat] at h
  exact h

#print axioms cells_checked
#print axioms facePacked
end D4.Quartet.CertMass
