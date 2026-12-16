import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassOne
import CountSeedProductMassOne10
import CountSeedDataMassOne10
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne10C10
noncomputable section
open B810
theorem positive_piece : Nonnegative 384 16 1353831536967906789052259122184668434201722379672653044281110091592002642218209288364737232418846044848128 y13 := by
  have col : rangeOK (colOK 384 8 P13 V) 0 103 = true := (merge (k:=54) (m:=49) (merge (k:=24) (m:=30) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C0 C6) (merge (k:=6) (m:=6) C12 C18)) (merge (k:=12) (m:=18) (merge (k:=6) (m:=6) C24 C30) (merge (k:=6) (m:=12) C36 (merge (k:=6) (m:=6) C42 C48)))) (merge (k:=24) (m:=25) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C54 C60) (merge (k:=6) (m:=6) C66 C72)) (merge (k:=12) (m:=13) (merge (k:=6) (m:=6) C78 C84) (merge (k:=6) (m:=7) C90 (merge (k:=6) (m:=1) C96 C102)))))
  have row : rangeOK (walkOK D4.Seed.GramMassOne.G1 103 V R) 0 103 = true := (merge (k:=48) (m:=55) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) L0 L12) (merge (k:=12) (m:=12) L24 L36)) (merge (k:=24) (m:=31) (merge (k:=12) (m:=12) L48 L60) (merge (k:=12) (m:=19) L72 (merge (k:=12) (m:=7) L84 L96))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassOne.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P13.fixed 384 6 8 bias 8 (rvec 103 R) = y13 := ok13
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassOne10C10
namespace D4.Quartet.Cache.MassOne10
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := PayMassOne10C10.positive_piece
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassOne10
