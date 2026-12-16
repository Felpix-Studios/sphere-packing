import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassOne
import CountSeedProductMassOne21
import CountSeedDataMassOne21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne21C21
noncomputable section
open B821
theorem positive_piece : Nonnegative 384 16 28940970564351951109412425866654857017082813993757823156126056799124934576737028188185331477117999096266752 y18 := by
  have col : rangeOK (colOK 384 8 P18 V) 0 292 = true := (merge (k:=144) (m:=148) (merge (k:=72) (m:=72) (merge (k:=36) (m:=36) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C0 (merge (k:=6) (m:=6) C6 C12)) (merge (k:=6) (m:=12) C18 (merge (k:=6) (m:=6) C24 C30))) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C36 (merge (k:=6) (m:=6) C42 C48)) (merge (k:=6) (m:=12) C54 (merge (k:=6) (m:=6) C60 C66)))) (merge (k:=36) (m:=36) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C72 (merge (k:=6) (m:=6) C78 C84)) (merge (k:=6) (m:=12) C90 (merge (k:=6) (m:=6) C96 C102))) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C108 (merge (k:=6) (m:=6) C114 C120)) (merge (k:=6) (m:=12) C126 (merge (k:=6) (m:=6) C132 C138))))) (merge (k:=72) (m:=76) (merge (k:=36) (m:=36) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C144 (merge (k:=6) (m:=6) C150 C156)) (merge (k:=6) (m:=12) C162 (merge (k:=6) (m:=6) C168 C174))) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C180 (merge (k:=6) (m:=6) C186 C192)) (merge (k:=6) (m:=12) C198 (merge (k:=6) (m:=6) C204 C210)))) (merge (k:=36) (m:=40) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C216 (merge (k:=6) (m:=6) C222 C228)) (merge (k:=6) (m:=12) C234 (merge (k:=6) (m:=6) C240 C246))) (merge (k:=18) (m:=22) (merge (k:=6) (m:=12) C252 (merge (k:=6) (m:=6) C258 C264)) (merge (k:=12) (m:=10) (merge (k:=6) (m:=6) C270 C276) (merge (k:=6) (m:=4) C282 C288))))))
  have row : rangeOK (walkOK D4.Seed.GramMassOne.G2 292 V R) 0 292 = true := (merge (k:=144) (m:=148) (merge (k:=72) (m:=72) (merge (k:=32) (m:=40) (merge (k:=16) (m:=16) (merge (k:=8) (m:=8) L0 L8) (merge (k:=8) (m:=8) L16 L24)) (merge (k:=16) (m:=24) (merge (k:=8) (m:=8) L32 L40) (merge (k:=8) (m:=16) L48 (merge (k:=8) (m:=8) L56 L64)))) (merge (k:=32) (m:=40) (merge (k:=16) (m:=16) (merge (k:=8) (m:=8) L72 L80) (merge (k:=8) (m:=8) L88 L96)) (merge (k:=16) (m:=24) (merge (k:=8) (m:=8) L104 L112) (merge (k:=8) (m:=16) L120 (merge (k:=8) (m:=8) L128 L136))))) (merge (k:=72) (m:=76) (merge (k:=32) (m:=40) (merge (k:=16) (m:=16) (merge (k:=8) (m:=8) L144 L152) (merge (k:=8) (m:=8) L160 L168)) (merge (k:=16) (m:=24) (merge (k:=8) (m:=8) L176 L184) (merge (k:=8) (m:=16) L192 (merge (k:=8) (m:=8) L200 L208)))) (merge (k:=40) (m:=36) (merge (k:=16) (m:=24) (merge (k:=8) (m:=8) L216 L224) (merge (k:=8) (m:=16) L232 (merge (k:=8) (m:=8) L240 L248))) (merge (k:=16) (m:=20) (merge (k:=8) (m:=8) L256 L264) (merge (k:=8) (m:=12) L272 (merge (k:=8) (m:=4) L280 L288))))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassOne.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P18.fixed 384 6 8 bias 8 (rvec 292 R) = y18 := ok18
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassOne21C21
namespace D4.Quartet.Cache.MassOne21
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := PayMassOne21C21.positive_piece
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassOne21
