import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassEs1
import CountSeedProductMassEs12
import CountSeedDataMassEs12
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs12C40
noncomputable section
open B740
theorem positive_piece : Nonnegative 384 14 1172898050369059561930740085575424689991604533708105769974770892011951398387611131468124975422592637730816 y5 := by
  have col : rangeOK (colOK 384 7 P5 V) 0 171 = true := (merge (k:=84) (m:=87) (merge (k:=36) (m:=48) (merge (k:=12) (m:=24) C0 (merge (k:=12) (m:=12) C12 C24)) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C36 C48) (merge (k:=12) (m:=12) C60 C72))) (merge (k:=48) (m:=39) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C84 C96) (merge (k:=12) (m:=12) C108 C120)) (merge (k:=24) (m:=15) (merge (k:=12) (m:=12) C132 C144) (merge (k:=12) (m:=3) C156 C168))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G4 171 V R) 0 171 = true := (merge (k:=92) (m:=79) (merge (k:=46) (m:=46) (merge (k:=23) (m:=23) L0 L23) (merge (k:=23) (m:=23) L46 L69)) (merge (k:=46) (m:=33) (merge (k:=23) (m:=23) L92 L115) (merge (k:=23) (m:=10) L138 L161)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P5.fixed 384 6 7 bias 7 (rvec 171 R) = y5 := ok5
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs12C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs12C41
noncomputable section
open B741
theorem positive_piece : Nonnegative 384 14 1248957597282070947508824647627069083926319132458942973552517115418942161461319919291032527878477578240000 y5 := by
  have col : rangeOK (colOK 384 7 P5 V) 0 171 = true := (merge (k:=84) (m:=87) (merge (k:=36) (m:=48) (merge (k:=12) (m:=24) C0 (merge (k:=12) (m:=12) C12 C24)) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C36 C48) (merge (k:=12) (m:=12) C60 C72))) (merge (k:=48) (m:=39) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C84 C96) (merge (k:=12) (m:=12) C108 C120)) (merge (k:=24) (m:=15) (merge (k:=12) (m:=12) C132 C144) (merge (k:=12) (m:=3) C156 C168))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G4 171 V R) 0 171 = true := (merge (k:=92) (m:=79) (merge (k:=46) (m:=46) (merge (k:=23) (m:=23) L0 L23) (merge (k:=23) (m:=23) L46 L69)) (merge (k:=46) (m:=33) (merge (k:=23) (m:=23) L92 L115) (merge (k:=23) (m:=10) L138 L161)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P5.fixed 384 6 7 bias 7 (rvec 171 R) = y5 := ok5
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs12C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs12C42
noncomputable section
open B742
theorem positive_piece : Nonnegative 384 14 1121686897003643823529866678438110039858860238425895906554443215436402516930115930419146762249404862693376 y4 := by
  have col : rangeOK (colOK 384 7 P4 V) 0 171 = true := (merge (k:=84) (m:=87) (merge (k:=36) (m:=48) (merge (k:=12) (m:=24) C0 (merge (k:=12) (m:=12) C12 C24)) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C36 C48) (merge (k:=12) (m:=12) C60 C72))) (merge (k:=48) (m:=39) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C84 C96) (merge (k:=12) (m:=12) C108 C120)) (merge (k:=24) (m:=15) (merge (k:=12) (m:=12) C132 C144) (merge (k:=12) (m:=3) C156 C168))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G4 171 V R) 0 171 = true := (merge (k:=92) (m:=79) (merge (k:=46) (m:=46) (merge (k:=23) (m:=23) L0 L23) (merge (k:=23) (m:=23) L46 L69)) (merge (k:=46) (m:=33) (merge (k:=23) (m:=23) L92 L115) (merge (k:=23) (m:=10) L138 L161)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P4.fixed 384 6 7 bias 7 (rvec 171 R) = y4 := ok4
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs12C42
namespace D4.Quartet.Cache.MassEs12
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add PayMassEs12C40.positive_piece (Nonnegative.add PayMassEs12C41.positive_piece PayMassEs12C42.positive_piece))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassEs12
