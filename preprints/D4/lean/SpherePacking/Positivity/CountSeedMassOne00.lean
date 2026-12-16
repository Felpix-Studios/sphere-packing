import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassOne
import CountSeedProductMassOne00
import CountSeedDataMassOne00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne00C00
noncomputable section
open B800
theorem positive_piece : Nonnegative 384 16 10724827502491853194996656797362780065043357887999659559819247730812078828318042552907697964509453122273280 y16 := by
  have col : rangeOK (colOK 384 8 P16 V) 0 195 = true := (merge (k:=96) (m:=99) (merge (k:=48) (m:=48) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C0 C6) (merge (k:=6) (m:=6) C12 C18)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C24 C30) (merge (k:=6) (m:=6) C36 C42))) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C48 C54) (merge (k:=6) (m:=6) C60 C66)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C72 C78) (merge (k:=6) (m:=6) C84 C90)))) (merge (k:=48) (m:=51) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C96 C102) (merge (k:=6) (m:=6) C108 C114)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C120 C126) (merge (k:=6) (m:=6) C132 C138))) (merge (k:=24) (m:=27) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C144 C150) (merge (k:=6) (m:=6) C156 C162)) (merge (k:=12) (m:=15) (merge (k:=6) (m:=6) C168 C174) (merge (k:=6) (m:=9) C180 (merge (k:=6) (m:=3) C186 C192))))))
  have row : rangeOK (walkOK D4.Seed.GramMassOne.G0 195 V R) 0 195 = true := (merge (k:=96) (m:=99) (merge (k:=48) (m:=48) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) L0 L12) (merge (k:=12) (m:=12) L24 L36)) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) L48 L60) (merge (k:=12) (m:=12) L72 L84))) (merge (k:=48) (m:=51) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) L96 L108) (merge (k:=12) (m:=12) L120 L132)) (merge (k:=24) (m:=27) (merge (k:=12) (m:=12) L144 L156) (merge (k:=12) (m:=15) L168 (merge (k:=12) (m:=3) L180 L192)))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassOne.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P16.fixed 384 6 8 bias 8 (rvec 195 R) = y16 := ok16
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassOne00C00
namespace D4.Quartet.Cache.MassOne00
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := PayMassOne00C00.positive_piece
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassOne00
