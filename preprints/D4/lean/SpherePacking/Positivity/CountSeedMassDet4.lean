import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountGramSeedMassDet4
import CountSeedProductMassDet4
import CountSeedDataMassDet4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C00
noncomputable section
open B600
theorem positive_piece : Nonnegative 384 12 27927547444163468685615263975536527364305611838458417328717594107698483042186778508361444664676458692608 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 72 = true := (merge (k:=36) (m:=36) (merge (k:=18) (m:=18) C0 C18) (merge (k:=18) (m:=18) C36 C54))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G0 72 V R) 0 72 = true := (merge (k:=32) (m:=40) L0 (merge (k:=32) (m:=8) L32 L64))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 72 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C10
noncomputable section
open B610
theorem positive_piece : Nonnegative 384 12 1482724302697858639467332863590136595408352190425309416033342974798189634967726537703124870693363122176 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 29 = true := (merge (k:=18) (m:=11) C0 C18)
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G1 29 V R) 0 29 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 29 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C10
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C20
noncomputable section
open B620
theorem positive_piece : Nonnegative 384 12 48030143185391488173488321864887442160069519608607042410266931560752030364091315165992550408942256128000 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 95 = true := (merge (k:=54) (m:=41) (merge (k:=18) (m:=36) C0 (merge (k:=18) (m:=18) C18 C36)) (merge (k:=18) (m:=23) C54 (merge (k:=18) (m:=5) C72 C90)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G2 95 V R) 0 95 = true := (merge (k:=32) (m:=63) L0 (merge (k:=32) (m:=31) L32 L64))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 95 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C21
noncomputable section
open B621
theorem positive_piece : Nonnegative 384 12 54799736083806160623240556686925758608998627182149620415265766012851608180528469139633582316458166190080 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 95 = true := (merge (k:=54) (m:=41) (merge (k:=18) (m:=36) C0 (merge (k:=18) (m:=18) C18 C36)) (merge (k:=18) (m:=23) C54 (merge (k:=18) (m:=5) C72 C90)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G2 95 V R) 0 95 = true := (merge (k:=32) (m:=63) L0 (merge (k:=32) (m:=31) L32 L64))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 95 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C30
noncomputable section
open B630
theorem positive_piece : Nonnegative 384 12 102243960100871296289993354580489025850993070418546505145329094659434968315019844119539238056513708752896 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 124 = true := (merge (k:=54) (m:=70) (merge (k:=18) (m:=36) C0 (merge (k:=18) (m:=18) C18 C36)) (merge (k:=36) (m:=34) (merge (k:=18) (m:=18) C54 C72) (merge (k:=18) (m:=16) C90 C108)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G3 124 V R) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) L0 L32) (merge (k:=32) (m:=28) L64 L96))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 124 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C31
noncomputable section
open B631
theorem positive_piece : Nonnegative 384 12 117600111228093440769696239793743353566988406717066715622366514081423113714208351043246746923692168577024 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 124 = true := (merge (k:=54) (m:=70) (merge (k:=18) (m:=36) C0 (merge (k:=18) (m:=18) C18 C36)) (merge (k:=36) (m:=34) (merge (k:=18) (m:=18) C54 C72) (merge (k:=18) (m:=16) C90 C108)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G3 124 V R) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) L0 L32) (merge (k:=32) (m:=28) L64 L96))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 124 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C32
noncomputable section
open B632
theorem positive_piece : Nonnegative 384 12 114965458606109040925353417218462290071587394833810361172858467981899156594897625580511733867081814245376 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 124 = true := (merge (k:=54) (m:=70) (merge (k:=18) (m:=36) C0 (merge (k:=18) (m:=18) C18 C36)) (merge (k:=36) (m:=34) (merge (k:=18) (m:=18) C54 C72) (merge (k:=18) (m:=16) C90 C108)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G3 124 V R) 0 124 = true := (merge (k:=64) (m:=60) (merge (k:=32) (m:=32) L0 L32) (merge (k:=32) (m:=28) L64 L96))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 124 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C40
noncomputable section
open B640
theorem positive_piece : Nonnegative 384 12 35909554284845023010730453972676674379520895106334413653306653117772059768415480530444684680917889843200 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 87 = true := (merge (k:=36) (m:=51) (merge (k:=18) (m:=18) C0 C18) (merge (k:=18) (m:=33) C36 (merge (k:=18) (m:=15) C54 C72)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G4 87 V R) 0 87 = true := (merge (k:=32) (m:=55) L0 (merge (k:=32) (m:=23) L32 L64))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 87 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C41
noncomputable section
open B641
theorem positive_piece : Nonnegative 384 12 37580465297095208443525421551221534984738903888291280537716711265590249551048322860296337119013133877248 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 87 = true := (merge (k:=36) (m:=51) (merge (k:=18) (m:=18) C0 C18) (merge (k:=18) (m:=33) C36 (merge (k:=18) (m:=15) C54 C72)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G4 87 V R) 0 87 = true := (merge (k:=32) (m:=55) L0 (merge (k:=32) (m:=23) L32 L64))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 87 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C42
noncomputable section
open B642
theorem positive_piece : Nonnegative 384 12 32936857003685924717579914478006307719713846507740068882584546423897020513682106806665943611797963538432 y1 := by
  have col : rangeOK (colOK 384 6 P1 V) 0 87 = true := (merge (k:=36) (m:=51) (merge (k:=18) (m:=18) C0 C18) (merge (k:=18) (m:=33) C36 (merge (k:=18) (m:=15) C54 C72)))
  have row : rangeOK (walkOK D4.Seed.GramMassDet4.G4 87 V R) 0 87 = true := (merge (k:=32) (m:=55) L0 (merge (k:=32) (m:=23) L32 L64))
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassDet4.G4_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P1.fixed 384 6 6 bias 6 (rvec 87 R) = y1 := ok1
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassDet4C42
namespace D4.Quartet.Cache.MassDet4
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add (Nonnegative.add PayMassDet4C00.positive_piece PayMassDet4C10.positive_piece) (Nonnegative.add PayMassDet4C20.positive_piece (Nonnegative.add PayMassDet4C21.positive_piece PayMassDet4C30.positive_piece))) (Nonnegative.add (Nonnegative.add PayMassDet4C31.positive_piece PayMassDet4C32.positive_piece) (Nonnegative.add PayMassDet4C40.positive_piece (Nonnegative.add PayMassDet4C41.positive_piece PayMassDet4C42.positive_piece))))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassDet4
