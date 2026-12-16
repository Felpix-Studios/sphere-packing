import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountGramDataMassDet4
import CountSeedBasis6Part0
import CountSeedBasis6Part1
import CountSeedBasis6Part2
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C00
noncomputable section
open B600 GramMassDet4
def R : List Int := seedRows% 72 G0 V
theorem L0 : rangeOK (walkOK G0 72 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G0 72 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G0 72 V R) 64 8 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 72 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 72 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 72 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 72 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 72 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 72 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 72 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 72 R 6 S3) (Run.add (Run.quickSource 384 6 bias 72 R 6 S4) (Run.add (Run.quickSource 384 6 bias 72 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C10
noncomputable section
open B610 GramMassDet4
def R : List Int := seedRows% 29 G1 V
theorem L0 : rangeOK (walkOK G1 29 V R) 0 29 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 4 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 4 (rvec 29 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 29 R 4 P0 y0 :=
  (Run.quickSource 384 6 bias 29 R 4 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 29 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 29 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 29 R)) (shortcut 384 6 bias 6 5 (Int.add (S6.quick 384 6 6 bias 5 (rvec 29 R)) (Int.add (S7.quick 384 6 6 bias 5 (rvec 29 R)) (Int.add (S8.quick 384 6 6 bias 5 (rvec 29 R)) (shortcut 384 6 bias 6 4 y0))))))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 29 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 29 R 6 S3) (Run.add (Run.quickSource 384 6 bias 29 R 6 S4) (Run.add (Run.quickSource 384 6 bias 29 R 6 S5) (Run.quickUp 6 (Run.add (Run.quickSource 384 6 bias 29 R 5 S6) (Run.add (Run.quickSource 384 6 bias 29 R 5 S7) (Run.add (Run.quickSource 384 6 bias 29 R 5 S8) (Run.quickUp 6 ok0)))))))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C10
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C20
noncomputable section
open B620 GramMassDet4
def R : List Int := seedRows% 95 G2 V
theorem L0 : rangeOK (walkOK G2 95 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G2 95 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G2 95 V R) 64 31 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 95 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 95 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 95 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 95 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 95 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 95 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 95 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 95 R 6 S3) (Run.add (Run.quickSource 384 6 bias 95 R 6 S4) (Run.add (Run.quickSource 384 6 bias 95 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C21
noncomputable section
open B621 GramMassDet4
def R : List Int := seedRows% 95 G2 V
theorem L0 : rangeOK (walkOK G2 95 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G2 95 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G2 95 V R) 64 31 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 95 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 95 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 95 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 95 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 95 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 95 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 95 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 95 R 6 S3) (Run.add (Run.quickSource 384 6 bias 95 R 6 S4) (Run.add (Run.quickSource 384 6 bias 95 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C30
noncomputable section
open B630 GramMassDet4
def R : List Int := seedRows% 124 G3 V
theorem L0 : rangeOK (walkOK G3 124 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G3 124 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G3 124 V R) 64 32 = true := by decide +kernel
theorem L96 : rangeOK (walkOK G3 124 V R) 96 28 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 124 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 124 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 124 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 124 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 124 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 124 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 124 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 124 R 6 S3) (Run.add (Run.quickSource 384 6 bias 124 R 6 S4) (Run.add (Run.quickSource 384 6 bias 124 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C31
noncomputable section
open B631 GramMassDet4
def R : List Int := seedRows% 124 G3 V
theorem L0 : rangeOK (walkOK G3 124 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G3 124 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G3 124 V R) 64 32 = true := by decide +kernel
theorem L96 : rangeOK (walkOK G3 124 V R) 96 28 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 124 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 124 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 124 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 124 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 124 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 124 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 124 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 124 R 6 S3) (Run.add (Run.quickSource 384 6 bias 124 R 6 S4) (Run.add (Run.quickSource 384 6 bias 124 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C32
noncomputable section
open B632 GramMassDet4
def R : List Int := seedRows% 124 G3 V
theorem L0 : rangeOK (walkOK G3 124 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G3 124 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G3 124 V R) 64 32 = true := by decide +kernel
theorem L96 : rangeOK (walkOK G3 124 V R) 96 28 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 124 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 124 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 124 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 124 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 124 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 124 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 124 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 124 R 6 S3) (Run.add (Run.quickSource 384 6 bias 124 R 6 S4) (Run.add (Run.quickSource 384 6 bias 124 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C40
noncomputable section
open B640 GramMassDet4
def R : List Int := seedRows% 87 G4 V
theorem L0 : rangeOK (walkOK G4 87 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G4 87 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G4 87 V R) 64 23 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 87 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 87 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 87 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 87 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 87 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 87 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 87 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 87 R 6 S3) (Run.add (Run.quickSource 384 6 bias 87 R 6 S4) (Run.add (Run.quickSource 384 6 bias 87 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C41
noncomputable section
open B641 GramMassDet4
def R : List Int := seedRows% 87 G4 V
theorem L0 : rangeOK (walkOK G4 87 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G4 87 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G4 87 V R) 64 23 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 87 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 87 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 87 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 87 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 87 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 87 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 87 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 87 R 6 S3) (Run.add (Run.quickSource 384 6 bias 87 R 6 S4) (Run.add (Run.quickSource 384 6 bias 87 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassDet4C42
noncomputable section
open B642 GramMassDet4
def R : List Int := seedRows% 87 G4 V
theorem L0 : rangeOK (walkOK G4 87 V R) 0 32 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G4 87 V R) 32 32 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G4 87 V R) 64 23 = true := by decide +kernel
def y0 : Int := seedEval% 384 6 5 P0 R
def e0 : Int := (S1.quick 384 6 6 bias 5 (rvec 87 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 6 bias 87 R 5 P0 y0 :=
  (Run.quickSource 384 6 bias 87 R 5 S1).finish eq0
def y1 : Int := seedNext% 384 6 6 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 6 bias 6 (rvec 87 R)) (Int.add (S4.quick 384 6 6 bias 6 (rvec 87 R)) (Int.add (S5.quick 384 6 6 bias 6 (rvec 87 R)) (shortcut 384 6 bias 6 5 y0))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 6 bias 87 R 6 P1 y1 :=
  (Run.add (Run.quickSource 384 6 bias 87 R 6 S3) (Run.add (Run.quickSource 384 6 bias 87 R 6 S4) (Run.add (Run.quickSource 384 6 bias 87 R 6 S5) (Run.quickUp 6 ok0)))).finish eq1
#print axioms L0
#print axioms ok1
end
end D4.Seed.PayMassDet4C42
