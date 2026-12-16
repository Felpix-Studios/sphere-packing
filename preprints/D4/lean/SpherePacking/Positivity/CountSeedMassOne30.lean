import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassOne
import CountSeedProductMassOne30
import CountSeedDataMassOne30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne30C30
noncomputable section
open B830
theorem positive_piece : Nonnegative 384 16 60758601807149928798536270647043938482791965454925744543292845361278417100723314514277764030065466796933120 y19 := by
  have col : rangeOK (colOK 384 8 P19 V) 0 395 = true := (merge (k:=198) (m:=197) (merge (k:=96) (m:=102) (merge (k:=48) (m:=48) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C0 C6) (merge (k:=6) (m:=6) C12 C18)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C24 C30) (merge (k:=6) (m:=6) C36 C42))) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C48 C54) (merge (k:=6) (m:=6) C60 C66)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C72 C78) (merge (k:=6) (m:=6) C84 C90)))) (merge (k:=48) (m:=54) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C96 C102) (merge (k:=6) (m:=6) C108 C114)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C120 C126) (merge (k:=6) (m:=6) C132 C138))) (merge (k:=24) (m:=30) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C144 C150) (merge (k:=6) (m:=6) C156 C162)) (merge (k:=12) (m:=18) (merge (k:=6) (m:=6) C168 C174) (merge (k:=6) (m:=12) C180 (merge (k:=6) (m:=6) C186 C192)))))) (merge (k:=96) (m:=101) (merge (k:=48) (m:=48) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C198 C204) (merge (k:=6) (m:=6) C210 C216)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C222 C228) (merge (k:=6) (m:=6) C234 C240))) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C246 C252) (merge (k:=6) (m:=6) C258 C264)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C270 C276) (merge (k:=6) (m:=6) C282 C288)))) (merge (k:=48) (m:=53) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C294 C300) (merge (k:=6) (m:=6) C306 C312)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C318 C324) (merge (k:=6) (m:=6) C330 C336))) (merge (k:=24) (m:=29) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C342 C348) (merge (k:=6) (m:=6) C354 C360)) (merge (k:=12) (m:=17) (merge (k:=6) (m:=6) C366 C372) (merge (k:=6) (m:=11) C378 (merge (k:=6) (m:=5) C384 C390)))))))
  have row : rangeOK (walkOK D4.Seed.GramMassOne.G3 395 V R) 0 395 = true := (merge (k:=198) (m:=197) (merge (k:=96) (m:=102) (merge (k:=48) (m:=48) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L0 L6) (merge (k:=6) (m:=6) L12 L18)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L24 L30) (merge (k:=6) (m:=6) L36 L42))) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L48 L54) (merge (k:=6) (m:=6) L60 L66)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L72 L78) (merge (k:=6) (m:=6) L84 L90)))) (merge (k:=48) (m:=54) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L96 L102) (merge (k:=6) (m:=6) L108 L114)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L120 L126) (merge (k:=6) (m:=6) L132 L138))) (merge (k:=24) (m:=30) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L144 L150) (merge (k:=6) (m:=6) L156 L162)) (merge (k:=12) (m:=18) (merge (k:=6) (m:=6) L168 L174) (merge (k:=6) (m:=12) L180 (merge (k:=6) (m:=6) L186 L192)))))) (merge (k:=96) (m:=101) (merge (k:=48) (m:=48) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L198 L204) (merge (k:=6) (m:=6) L210 L216)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L222 L228) (merge (k:=6) (m:=6) L234 L240))) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L246 L252) (merge (k:=6) (m:=6) L258 L264)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L270 L276) (merge (k:=6) (m:=6) L282 L288)))) (merge (k:=48) (m:=53) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L294 L300) (merge (k:=6) (m:=6) L306 L312)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L318 L324) (merge (k:=6) (m:=6) L330 L336))) (merge (k:=24) (m:=29) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) L342 L348) (merge (k:=6) (m:=6) L354 L360)) (merge (k:=12) (m:=17) (merge (k:=6) (m:=6) L366 L372) (merge (k:=6) (m:=11) L378 (merge (k:=6) (m:=5) L384 L390)))))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassOne.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P19.fixed 384 6 8 bias 8 (rvec 395 R) = y19 := ok19
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassOne30C30
namespace D4.Quartet.Cache.MassOne30
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := PayMassOne30C30.positive_piece
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassOne30
