import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassOne
import CountSeedProductMassOne41
import CountSeedDataMassOne41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne41C41
noncomputable section
open B841
theorem positive_piece : Nonnegative 384 16 31451209611017730423452172844901570437624905856348286716288755733384486182555618557727811076371585368588288 y18 := by
  have col : rangeOK (colOK 384 8 P18 V) 0 312 = true := (merge (k:=156) (m:=156) (merge (k:=78) (m:=78) (merge (k:=36) (m:=42) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C0 (merge (k:=6) (m:=6) C6 C12)) (merge (k:=6) (m:=12) C18 (merge (k:=6) (m:=6) C24 C30))) (merge (k:=18) (m:=24) (merge (k:=6) (m:=12) C36 (merge (k:=6) (m:=6) C42 C48)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C54 C60) (merge (k:=6) (m:=6) C66 C72)))) (merge (k:=36) (m:=42) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C78 (merge (k:=6) (m:=6) C84 C90)) (merge (k:=6) (m:=12) C96 (merge (k:=6) (m:=6) C102 C108))) (merge (k:=18) (m:=24) (merge (k:=6) (m:=12) C114 (merge (k:=6) (m:=6) C120 C126)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C132 C138) (merge (k:=6) (m:=6) C144 C150))))) (merge (k:=78) (m:=78) (merge (k:=36) (m:=42) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C156 (merge (k:=6) (m:=6) C162 C168)) (merge (k:=6) (m:=12) C174 (merge (k:=6) (m:=6) C180 C186))) (merge (k:=18) (m:=24) (merge (k:=6) (m:=12) C192 (merge (k:=6) (m:=6) C198 C204)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C210 C216) (merge (k:=6) (m:=6) C222 C228)))) (merge (k:=36) (m:=42) (merge (k:=18) (m:=18) (merge (k:=6) (m:=12) C234 (merge (k:=6) (m:=6) C240 C246)) (merge (k:=6) (m:=12) C252 (merge (k:=6) (m:=6) C258 C264))) (merge (k:=18) (m:=24) (merge (k:=6) (m:=12) C270 (merge (k:=6) (m:=6) C276 C282)) (merge (k:=12) (m:=12) (merge (k:=6) (m:=6) C288 C294) (merge (k:=6) (m:=6) C300 C306))))))
  have row : rangeOK (walkOK D4.Seed.GramMassOne.G4 312 V R) 0 312 = true := (merge (k:=154) (m:=158) (merge (k:=77) (m:=77) (merge (k:=35) (m:=42) (merge (k:=14) (m:=21) (merge (k:=7) (m:=7) L0 L7) (merge (k:=7) (m:=14) L14 (merge (k:=7) (m:=7) L21 L28))) (merge (k:=21) (m:=21) (merge (k:=7) (m:=14) L35 (merge (k:=7) (m:=7) L42 L49)) (merge (k:=7) (m:=14) L56 (merge (k:=7) (m:=7) L63 L70)))) (merge (k:=35) (m:=42) (merge (k:=14) (m:=21) (merge (k:=7) (m:=7) L77 L84) (merge (k:=7) (m:=14) L91 (merge (k:=7) (m:=7) L98 L105))) (merge (k:=21) (m:=21) (merge (k:=7) (m:=14) L112 (merge (k:=7) (m:=7) L119 L126)) (merge (k:=7) (m:=14) L133 (merge (k:=7) (m:=7) L140 L147))))) (merge (k:=77) (m:=81) (merge (k:=35) (m:=42) (merge (k:=14) (m:=21) (merge (k:=7) (m:=7) L154 L161) (merge (k:=7) (m:=14) L168 (merge (k:=7) (m:=7) L175 L182))) (merge (k:=21) (m:=21) (merge (k:=7) (m:=14) L189 (merge (k:=7) (m:=7) L196 L203)) (merge (k:=7) (m:=14) L210 (merge (k:=7) (m:=7) L217 L224)))) (merge (k:=42) (m:=39) (merge (k:=21) (m:=21) (merge (k:=7) (m:=14) L231 (merge (k:=7) (m:=7) L238 L245)) (merge (k:=7) (m:=14) L252 (merge (k:=7) (m:=7) L259 L266))) (merge (k:=21) (m:=18) (merge (k:=7) (m:=14) L273 (merge (k:=7) (m:=7) L280 L287)) (merge (k:=7) (m:=11) L294 (merge (k:=7) (m:=4) L301 L308))))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassOne.G4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P18.fixed 384 6 8 bias 8 (rvec 312 R) = y18 := ok18
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassOne41C41
namespace D4.Quartet.Cache.MassOne41
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := PayMassOne41C41.positive_piece
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassOne41
