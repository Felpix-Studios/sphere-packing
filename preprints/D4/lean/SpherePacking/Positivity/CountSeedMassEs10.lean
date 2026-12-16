import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassEs1
import CountSeedProductMassEs10
import CountSeedDataMassEs10
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C00
noncomputable section
open B700
theorem positive_piece : Nonnegative 384 14 557077025117912901503331728252948795843389530778448852782614673150871987619891668581378127087284518912000 y4 := by
  have col : rangeOK (colOK 384 7 P4 V) 0 120 = true := (merge (k:=60) (m:=60) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=24) C24 (merge (k:=12) (m:=12) C36 C48))) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C60 C72) (merge (k:=12) (m:=24) C84 (merge (k:=12) (m:=12) C96 C108))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G0 120 V R) 0 120 = true := (merge (k:=48) (m:=72) (merge (k:=24) (m:=24) L0 L24) (merge (k:=24) (m:=48) L48 (merge (k:=24) (m:=24) L72 L96)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P4.fixed 384 6 7 bias 7 (rvec 120 R) = y4 := ok4
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs10C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C10
noncomputable section
open B710
theorem positive_piece : Nonnegative 384 14 62082497348119085007030153425184554983476559576488973008528266055585312034659422513452942587594012622848 y4 := by
  have col : rangeOK (colOK 384 7 P4 V) 0 57 = true := (merge (k:=24) (m:=33) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=21) C24 (merge (k:=12) (m:=9) C36 C48)))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G1 57 V R) 0 57 = true := (merge (k:=24) (m:=33) L0 (merge (k:=24) (m:=9) L24 L48))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P4.fixed 384 6 7 bias 7 (rvec 57 R) = y4 := ok4
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs10C10
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C20
noncomputable section
open B720
theorem positive_piece : Nonnegative 384 14 1261137211341056329448152166344962155539762786320209607668521553125649020565423560260106848046016221937664 y4 := by
  have col : rangeOK (colOK 384 7 P4 V) 0 171 = true := (merge (k:=84) (m:=87) (merge (k:=36) (m:=48) (merge (k:=12) (m:=24) C0 (merge (k:=12) (m:=12) C12 C24)) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C36 C48) (merge (k:=12) (m:=12) C60 C72))) (merge (k:=48) (m:=39) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C84 C96) (merge (k:=12) (m:=12) C108 C120)) (merge (k:=24) (m:=15) (merge (k:=12) (m:=12) C132 C144) (merge (k:=12) (m:=3) C156 C168))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G2 171 V R) 0 171 = true := (merge (k:=92) (m:=79) (merge (k:=46) (m:=46) (merge (k:=23) (m:=23) L0 L23) (merge (k:=23) (m:=23) L46 L69)) (merge (k:=46) (m:=33) (merge (k:=23) (m:=23) L92 L115) (merge (k:=23) (m:=10) L138 L161)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P4.fixed 384 6 7 bias 7 (rvec 171 R) = y4 := ok4
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs10C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C21
noncomputable section
open B721
theorem positive_piece : Nonnegative 384 14 1389869229881414364472179272137150228032824982641359653123805324744364651648196885869773086088030895210496 y4 := by
  have col : rangeOK (colOK 384 7 P4 V) 0 171 = true := (merge (k:=84) (m:=87) (merge (k:=36) (m:=48) (merge (k:=12) (m:=24) C0 (merge (k:=12) (m:=12) C12 C24)) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C36 C48) (merge (k:=12) (m:=12) C60 C72))) (merge (k:=48) (m:=39) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C84 C96) (merge (k:=12) (m:=12) C108 C120)) (merge (k:=24) (m:=15) (merge (k:=12) (m:=12) C132 C144) (merge (k:=12) (m:=3) C156 C168))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G2 171 V R) 0 171 = true := (merge (k:=92) (m:=79) (merge (k:=46) (m:=46) (merge (k:=23) (m:=23) L0 L23) (merge (k:=23) (m:=23) L46 L69)) (merge (k:=46) (m:=33) (merge (k:=23) (m:=23) L92 L115) (merge (k:=23) (m:=10) L138 L161)))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P4.fixed 384 6 7 bias 7 (rvec 171 R) = y4 := ok4
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs10C21
namespace D4.Quartet.Cache.MassEs10
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add PayMassEs10C00.positive_piece PayMassEs10C10.positive_piece) (Nonnegative.add PayMassEs10C20.positive_piece PayMassEs10C21.positive_piece))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassEs10
