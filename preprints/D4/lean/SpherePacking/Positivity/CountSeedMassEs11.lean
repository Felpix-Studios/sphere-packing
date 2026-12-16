import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassEs1
import CountSeedProductMassEs11
import CountSeedDataMassEs11
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs11C30
noncomputable section
open B730
theorem positive_piece : Nonnegative 384 14 2751662711299199302062983435221501606858591900762377352383387908581977937257769914207074428635127480320000 y5 := by
  have col : rangeOK (colOK 384 7 P5 V) 0 228 = true := (merge (k:=108) (m:=120) (merge (k:=48) (m:=60) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=12) C24 C36)) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C48 C60) (merge (k:=12) (m:=24) C72 (merge (k:=12) (m:=12) C84 C96)))) (merge (k:=60) (m:=60) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C108 C120) (merge (k:=12) (m:=24) C132 (merge (k:=12) (m:=12) C144 C156))) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C168 C180) (merge (k:=12) (m:=24) C192 (merge (k:=12) (m:=12) C204 C216)))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G3 228 V R) 0 228 = true := (merge (k:=119) (m:=109) (merge (k:=51) (m:=68) (merge (k:=17) (m:=34) L0 (merge (k:=17) (m:=17) L17 L34)) (merge (k:=34) (m:=34) (merge (k:=17) (m:=17) L51 L68) (merge (k:=17) (m:=17) L85 L102))) (merge (k:=51) (m:=58) (merge (k:=17) (m:=34) L119 (merge (k:=17) (m:=17) L136 L153)) (merge (k:=34) (m:=24) (merge (k:=17) (m:=17) L170 L187) (merge (k:=17) (m:=7) L204 L221))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P5.fixed 384 6 7 bias 7 (rvec 228 R) = y5 := ok5
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs11C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs11C31
noncomputable section
open B731
theorem positive_piece : Nonnegative 384 14 3146639482303324431788395925100385733899045899285446954594569233053302044751505582314095734061409215971328 y6 := by
  have col : rangeOK (colOK 384 7 P6 V) 0 228 = true := (merge (k:=108) (m:=120) (merge (k:=48) (m:=60) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=12) C24 C36)) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C48 C60) (merge (k:=12) (m:=24) C72 (merge (k:=12) (m:=12) C84 C96)))) (merge (k:=60) (m:=60) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C108 C120) (merge (k:=12) (m:=24) C132 (merge (k:=12) (m:=12) C144 C156))) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C168 C180) (merge (k:=12) (m:=24) C192 (merge (k:=12) (m:=12) C204 C216)))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G3 228 V R) 0 228 = true := (merge (k:=119) (m:=109) (merge (k:=51) (m:=68) (merge (k:=17) (m:=34) L0 (merge (k:=17) (m:=17) L17 L34)) (merge (k:=34) (m:=34) (merge (k:=17) (m:=17) L51 L68) (merge (k:=17) (m:=17) L85 L102))) (merge (k:=51) (m:=58) (merge (k:=17) (m:=34) L119 (merge (k:=17) (m:=17) L136 L153)) (merge (k:=34) (m:=24) (merge (k:=17) (m:=17) L170 L187) (merge (k:=17) (m:=7) L204 L221))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P6.fixed 384 6 7 bias 7 (rvec 228 R) = y6 := ok6
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs11C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs11C32
noncomputable section
open B732
theorem positive_piece : Nonnegative 384 14 3061683673574141881708529703005615456769298073169564369011048395150198132784825520180045947757481112371200 y6 := by
  have col : rangeOK (colOK 384 7 P6 V) 0 228 = true := (merge (k:=108) (m:=120) (merge (k:=48) (m:=60) (merge (k:=24) (m:=24) (merge (k:=12) (m:=12) C0 C12) (merge (k:=12) (m:=12) C24 C36)) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C48 C60) (merge (k:=12) (m:=24) C72 (merge (k:=12) (m:=12) C84 C96)))) (merge (k:=60) (m:=60) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C108 C120) (merge (k:=12) (m:=24) C132 (merge (k:=12) (m:=12) C144 C156))) (merge (k:=24) (m:=36) (merge (k:=12) (m:=12) C168 C180) (merge (k:=12) (m:=24) C192 (merge (k:=12) (m:=12) C204 C216)))))
  have row : rangeOK (walkOK D4.Seed.GramMassEs1.G3 228 V R) 0 228 = true := (merge (k:=119) (m:=109) (merge (k:=51) (m:=68) (merge (k:=17) (m:=34) L0 (merge (k:=17) (m:=17) L17 L34)) (merge (k:=34) (m:=34) (merge (k:=17) (m:=17) L51 L68) (merge (k:=17) (m:=17) L85 L102))) (merge (k:=51) (m:=58) (merge (k:=17) (m:=34) L119 (merge (k:=17) (m:=17) L136 L153)) (merge (k:=34) (m:=24) (merge (k:=17) (m:=17) L170 L187) (merge (k:=17) (m:=7) L204 L221))))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs1.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P6.fixed 384 6 7 bias 7 (rvec 228 R) = y6 := ok6
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs11C32
namespace D4.Quartet.Cache.MassEs11
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add PayMassEs11C30.positive_piece (Nonnegative.add PayMassEs11C31.positive_piece PayMassEs11C32.positive_piece))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassEs11
