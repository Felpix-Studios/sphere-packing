import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountGramDataMassEs1
import CountSeedBasis7Part0
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C00
noncomputable section
open B700 GramMassEs1
def R : List Int := seedRows% 120 G0 V
theorem L0 : rangeOK (walkOK G0 120 V R) 0 24 = true := by decide +kernel
theorem L24 : rangeOK (walkOK G0 120 V R) 24 24 = true := by decide +kernel
theorem L48 : rangeOK (walkOK G0 120 V R) 48 24 = true := by decide +kernel
theorem L72 : rangeOK (walkOK G0 120 V R) 72 24 = true := by decide +kernel
theorem L96 : rangeOK (walkOK G0 120 V R) 96 24 = true := by decide +kernel
def y0 : Int := seedEval% 384 7 6 P0 R
def e0 : Int := (S1.quick 384 6 7 bias 6 (rvec 120 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 7 bias 120 R 6 P0 y0 :=
  (Run.quickSource 384 7 bias 120 R 6 S1).finish eq0
def y1 : Int := seedEval% 384 7 4 P1 R
def e1 : Int := (S3.quick 384 6 7 bias 4 (rvec 120 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 7 bias 120 R 4 P1 y1 :=
  (Run.quickSource 384 7 bias 120 R 4 S3).finish eq1
def y2 : Int := seedNext% 384 7 6 P2 R [P1] [y1]
def e2 : Int := (shortcut 384 7 bias 6 5 (Int.add (S5.quick 384 6 7 bias 5 (rvec 120 R)) (Int.add (S6.quick 384 6 7 bias 5 (rvec 120 R)) (Int.add (S7.quick 384 6 7 bias 5 (rvec 120 R)) (shortcut 384 7 bias 6 4 y1)))))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 7 bias 120 R 6 P2 y2 :=
  (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 120 R 5 S5) (Run.add (Run.quickSource 384 7 bias 120 R 5 S6) (Run.add (Run.quickSource 384 7 bias 120 R 5 S7) (Run.quickUp 6 ok1))))).finish eq2
def y3 : Int := seedNext% 384 7 6 P3 R [P2] [y2]
def e3 : Int := (Int.add (S9.quick 384 6 7 bias 6 (rvec 120 R)) (Int.add (S10.quick 384 6 7 bias 6 (rvec 120 R)) (Int.add (S11.quick 384 6 7 bias 6 (rvec 120 R)) y2)))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 7 bias 120 R 6 P3 y3 :=
  (Run.add (Run.quickSource 384 7 bias 120 R 6 S9) (Run.add (Run.quickSource 384 7 bias 120 R 6 S10) (Run.add (Run.quickSource 384 7 bias 120 R 6 S11) ok2))).finish eq3
def y4 : Int := seedNext% 384 7 7 P4 R [P0,P3] [y0,y3]
def e4 : Int := (Int.add (S13.quick 384 6 7 bias 7 (rvec 120 R)) (Int.add (S14.quick 384 6 7 bias 7 (rvec 120 R)) (Int.add (shortcut 384 7 bias 5 6 y0) (shortcut 384 7 bias 6 6 y3))))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 7 bias 120 R 7 P4 y4 :=
  (Run.add (Run.quickSource 384 7 bias 120 R 7 S13) (Run.add (Run.quickSource 384 7 bias 120 R 7 S14) (Run.add (Run.quickUp 5 ok0) (Run.quickUp 6 ok3)))).finish eq4
#print axioms L0
#print axioms ok4
end
end D4.Seed.PayMassEs10C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C10
noncomputable section
open B710 GramMassEs1
def R : List Int := seedRows% 57 G1 V
theorem L0 : rangeOK (walkOK G1 57 V R) 0 24 = true := by decide +kernel
theorem L24 : rangeOK (walkOK G1 57 V R) 24 24 = true := by decide +kernel
theorem L48 : rangeOK (walkOK G1 57 V R) 48 9 = true := by decide +kernel
def y0 : Int := seedEval% 384 7 6 P0 R
def e0 : Int := (S1.quick 384 6 7 bias 6 (rvec 57 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 7 bias 57 R 6 P0 y0 :=
  (Run.quickSource 384 7 bias 57 R 6 S1).finish eq0
def y1 : Int := seedEval% 384 7 4 P1 R
def e1 : Int := (S3.quick 384 6 7 bias 4 (rvec 57 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 7 bias 57 R 4 P1 y1 :=
  (Run.quickSource 384 7 bias 57 R 4 S3).finish eq1
def y2 : Int := seedEval% 384 7 5 P2 R
def e2 : Int := (S5.quick 384 6 7 bias 5 (rvec 57 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 7 bias 57 R 5 P2 y2 :=
  (Run.quickSource 384 7 bias 57 R 5 S5).finish eq2
def y3 : Int := seedNext% 384 7 6 P3 R [P1,P2] [y1,y2]
def e3 : Int := (Int.add (S7.quick 384 6 7 bias 6 (rvec 57 R)) (Int.add (S8.quick 384 6 7 bias 6 (rvec 57 R)) (Int.add (shortcut 384 7 bias 5 5 (Int.add (S9.quick 384 6 7 bias 5 (rvec 57 R)) (Int.add (S10.quick 384 6 7 bias 5 (rvec 57 R)) (Int.add (S11.quick 384 6 7 bias 5 (rvec 57 R)) (shortcut 384 7 bias 5 4 y1))))) (shortcut 384 7 bias 6 5 (Int.add (S12.quick 384 6 7 bias 5 (rvec 57 R)) y2)))))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 7 bias 57 R 6 P3 y3 :=
  (Run.add (Run.quickSource 384 7 bias 57 R 6 S7) (Run.add (Run.quickSource 384 7 bias 57 R 6 S8) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 7 bias 57 R 5 S9) (Run.add (Run.quickSource 384 7 bias 57 R 5 S10) (Run.add (Run.quickSource 384 7 bias 57 R 5 S11) (Run.quickUp 5 ok1))))) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 57 R 5 S12) ok2))))).finish eq3
def y4 : Int := seedNext% 384 7 7 P4 R [P0,P3] [y0,y3]
def e4 : Int := (Int.add (S14.quick 384 6 7 bias 7 (rvec 57 R)) (Int.add (S15.quick 384 6 7 bias 7 (rvec 57 R)) (Int.add (shortcut 384 7 bias 5 6 y0) (shortcut 384 7 bias 6 6 y3))))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 7 bias 57 R 7 P4 y4 :=
  (Run.add (Run.quickSource 384 7 bias 57 R 7 S14) (Run.add (Run.quickSource 384 7 bias 57 R 7 S15) (Run.add (Run.quickUp 5 ok0) (Run.quickUp 6 ok3)))).finish eq4
#print axioms L0
#print axioms ok4
end
end D4.Seed.PayMassEs10C10
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C20
noncomputable section
open B720 GramMassEs1
def R : List Int := seedRows% 171 G2 V
theorem L0 : rangeOK (walkOK G2 171 V R) 0 23 = true := by decide +kernel
theorem L23 : rangeOK (walkOK G2 171 V R) 23 23 = true := by decide +kernel
theorem L46 : rangeOK (walkOK G2 171 V R) 46 23 = true := by decide +kernel
theorem L69 : rangeOK (walkOK G2 171 V R) 69 23 = true := by decide +kernel
theorem L92 : rangeOK (walkOK G2 171 V R) 92 23 = true := by decide +kernel
theorem L115 : rangeOK (walkOK G2 171 V R) 115 23 = true := by decide +kernel
theorem L138 : rangeOK (walkOK G2 171 V R) 138 23 = true := by decide +kernel
theorem L161 : rangeOK (walkOK G2 171 V R) 161 10 = true := by decide +kernel
def y0 : Int := seedEval% 384 7 6 P0 R
def e0 : Int := (S1.quick 384 6 7 bias 6 (rvec 171 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 7 bias 171 R 6 P0 y0 :=
  (Run.quickSource 384 7 bias 171 R 6 S1).finish eq0
def y1 : Int := seedEval% 384 7 4 P1 R
def e1 : Int := (S3.quick 384 6 7 bias 4 (rvec 171 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 7 bias 171 R 4 P1 y1 :=
  (Run.quickSource 384 7 bias 171 R 4 S3).finish eq1
def y2 : Int := seedNext% 384 7 6 P2 R [P1] [y1]
def e2 : Int := (shortcut 384 7 bias 6 5 (Int.add (S5.quick 384 6 7 bias 5 (rvec 171 R)) (Int.add (S6.quick 384 6 7 bias 5 (rvec 171 R)) (Int.add (S7.quick 384 6 7 bias 5 (rvec 171 R)) (shortcut 384 7 bias 6 4 y1)))))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 7 bias 171 R 6 P2 y2 :=
  (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 171 R 5 S5) (Run.add (Run.quickSource 384 7 bias 171 R 5 S6) (Run.add (Run.quickSource 384 7 bias 171 R 5 S7) (Run.quickUp 6 ok1))))).finish eq2
def y3 : Int := seedNext% 384 7 6 P3 R [P2] [y2]
def e3 : Int := (Int.add (S9.quick 384 6 7 bias 6 (rvec 171 R)) (Int.add (S10.quick 384 6 7 bias 6 (rvec 171 R)) (Int.add (S11.quick 384 6 7 bias 6 (rvec 171 R)) y2)))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 7 bias 171 R 6 P3 y3 :=
  (Run.add (Run.quickSource 384 7 bias 171 R 6 S9) (Run.add (Run.quickSource 384 7 bias 171 R 6 S10) (Run.add (Run.quickSource 384 7 bias 171 R 6 S11) ok2))).finish eq3
def y4 : Int := seedNext% 384 7 7 P4 R [P0,P3] [y0,y3]
def e4 : Int := (Int.add (S13.quick 384 6 7 bias 7 (rvec 171 R)) (Int.add (S14.quick 384 6 7 bias 7 (rvec 171 R)) (Int.add (shortcut 384 7 bias 5 6 y0) (shortcut 384 7 bias 6 6 y3))))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 7 bias 171 R 7 P4 y4 :=
  (Run.add (Run.quickSource 384 7 bias 171 R 7 S13) (Run.add (Run.quickSource 384 7 bias 171 R 7 S14) (Run.add (Run.quickUp 5 ok0) (Run.quickUp 6 ok3)))).finish eq4
#print axioms L0
#print axioms ok4
end
end D4.Seed.PayMassEs10C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs10C21
noncomputable section
open B721 GramMassEs1
def R : List Int := seedRows% 171 G2 V
theorem L0 : rangeOK (walkOK G2 171 V R) 0 23 = true := by decide +kernel
theorem L23 : rangeOK (walkOK G2 171 V R) 23 23 = true := by decide +kernel
theorem L46 : rangeOK (walkOK G2 171 V R) 46 23 = true := by decide +kernel
theorem L69 : rangeOK (walkOK G2 171 V R) 69 23 = true := by decide +kernel
theorem L92 : rangeOK (walkOK G2 171 V R) 92 23 = true := by decide +kernel
theorem L115 : rangeOK (walkOK G2 171 V R) 115 23 = true := by decide +kernel
theorem L138 : rangeOK (walkOK G2 171 V R) 138 23 = true := by decide +kernel
theorem L161 : rangeOK (walkOK G2 171 V R) 161 10 = true := by decide +kernel
def y0 : Int := seedEval% 384 7 6 P0 R
def e0 : Int := (S1.quick 384 6 7 bias 6 (rvec 171 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 7 bias 171 R 6 P0 y0 :=
  (Run.quickSource 384 7 bias 171 R 6 S1).finish eq0
def y1 : Int := seedEval% 384 7 4 P1 R
def e1 : Int := (S3.quick 384 6 7 bias 4 (rvec 171 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 7 bias 171 R 4 P1 y1 :=
  (Run.quickSource 384 7 bias 171 R 4 S3).finish eq1
def y2 : Int := seedNext% 384 7 6 P2 R [P1] [y1]
def e2 : Int := (shortcut 384 7 bias 6 5 (Int.add (S5.quick 384 6 7 bias 5 (rvec 171 R)) (Int.add (S6.quick 384 6 7 bias 5 (rvec 171 R)) (Int.add (S7.quick 384 6 7 bias 5 (rvec 171 R)) (shortcut 384 7 bias 6 4 y1)))))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 7 bias 171 R 6 P2 y2 :=
  (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 171 R 5 S5) (Run.add (Run.quickSource 384 7 bias 171 R 5 S6) (Run.add (Run.quickSource 384 7 bias 171 R 5 S7) (Run.quickUp 6 ok1))))).finish eq2
def y3 : Int := seedNext% 384 7 6 P3 R [P2] [y2]
def e3 : Int := (Int.add (S9.quick 384 6 7 bias 6 (rvec 171 R)) (Int.add (S10.quick 384 6 7 bias 6 (rvec 171 R)) (Int.add (S11.quick 384 6 7 bias 6 (rvec 171 R)) y2)))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 7 bias 171 R 6 P3 y3 :=
  (Run.add (Run.quickSource 384 7 bias 171 R 6 S9) (Run.add (Run.quickSource 384 7 bias 171 R 6 S10) (Run.add (Run.quickSource 384 7 bias 171 R 6 S11) ok2))).finish eq3
def y4 : Int := seedNext% 384 7 7 P4 R [P0,P3] [y0,y3]
def e4 : Int := (Int.add (S13.quick 384 6 7 bias 7 (rvec 171 R)) (Int.add (S14.quick 384 6 7 bias 7 (rvec 171 R)) (Int.add (shortcut 384 7 bias 5 6 y0) (shortcut 384 7 bias 6 6 y3))))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 7 bias 171 R 7 P4 y4 :=
  (Run.add (Run.quickSource 384 7 bias 171 R 7 S13) (Run.add (Run.quickSource 384 7 bias 171 R 7 S14) (Run.add (Run.quickUp 5 ok0) (Run.quickUp 6 ok3)))).finish eq4
#print axioms L0
#print axioms ok4
end
end D4.Seed.PayMassEs10C21
