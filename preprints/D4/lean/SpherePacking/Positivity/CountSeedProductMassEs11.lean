import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountGramDataMassEs1
import CountSeedBasis7Part1
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs11C30
noncomputable section
open B730 GramMassEs1
def R : List Int := seedRows% 228 G3 V
theorem L0 : rangeOK (walkOK G3 228 V R) 0 17 = true := by decide +kernel
theorem L17 : rangeOK (walkOK G3 228 V R) 17 17 = true := by decide +kernel
theorem L34 : rangeOK (walkOK G3 228 V R) 34 17 = true := by decide +kernel
theorem L51 : rangeOK (walkOK G3 228 V R) 51 17 = true := by decide +kernel
theorem L68 : rangeOK (walkOK G3 228 V R) 68 17 = true := by decide +kernel
theorem L85 : rangeOK (walkOK G3 228 V R) 85 17 = true := by decide +kernel
theorem L102 : rangeOK (walkOK G3 228 V R) 102 17 = true := by decide +kernel
theorem L119 : rangeOK (walkOK G3 228 V R) 119 17 = true := by decide +kernel
theorem L136 : rangeOK (walkOK G3 228 V R) 136 17 = true := by decide +kernel
theorem L153 : rangeOK (walkOK G3 228 V R) 153 17 = true := by decide +kernel
theorem L170 : rangeOK (walkOK G3 228 V R) 170 17 = true := by decide +kernel
theorem L187 : rangeOK (walkOK G3 228 V R) 187 17 = true := by decide +kernel
theorem L204 : rangeOK (walkOK G3 228 V R) 204 17 = true := by decide +kernel
theorem L221 : rangeOK (walkOK G3 228 V R) 221 7 = true := by decide +kernel
def y0 : Int := seedEval% 384 7 6 P0 R
def e0 : Int := (S1.quick 384 6 7 bias 6 (rvec 228 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 7 bias 228 R 6 P0 y0 :=
  (Run.quickSource 384 7 bias 228 R 6 S1).finish eq0
def y1 : Int := seedEval% 384 7 6 P1 R
def e1 : Int := (S3.quick 384 6 7 bias 6 (rvec 228 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 7 bias 228 R 6 P1 y1 :=
  (Run.quickSource 384 7 bias 228 R 6 S3).finish eq1
def y2 : Int := seedEval% 384 7 4 P2 R
def e2 : Int := (S5.quick 384 6 7 bias 4 (rvec 228 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 7 bias 228 R 4 P2 y2 :=
  (Run.quickSource 384 7 bias 228 R 4 S5).finish eq2
def y3 : Int := seedNext% 384 7 5 P3 R [P2] [y2]
def e3 : Int := (Int.add (S7.quick 384 6 7 bias 5 (rvec 228 R)) (Int.add (S8.quick 384 6 7 bias 5 (rvec 228 R)) (Int.add (S9.quick 384 6 7 bias 5 (rvec 228 R)) (shortcut 384 7 bias 6 4 y2))))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 7 bias 228 R 5 P3 y3 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 5 S7) (Run.add (Run.quickSource 384 7 bias 228 R 5 S8) (Run.add (Run.quickSource 384 7 bias 228 R 5 S9) (Run.quickUp 6 ok2)))).finish eq3
def y4 : Int := seedNext% 384 7 6 P4 R [P3] [y3]
def e4 : Int := (Int.add (S11.quick 384 6 7 bias 6 (rvec 228 R)) (Int.add (S12.quick 384 6 7 bias 6 (rvec 228 R)) (shortcut 384 7 bias 6 5 y3)))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 7 bias 228 R 6 P4 y4 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 6 S11) (Run.add (Run.quickSource 384 7 bias 228 R 6 S12) (Run.quickUp 6 ok3))).finish eq4
def y5 : Int := seedNext% 384 7 7 P5 R [P0,P1,P4] [y0,y1,y4]
def e5 : Int := (Int.add (S14.quick 384 6 7 bias 7 (rvec 228 R)) (Int.add (shortcut 384 7 bias 4 6 y0) (Int.add (shortcut 384 7 bias 5 6 (Int.add (S15.quick 384 6 7 bias 6 (rvec 228 R)) y1)) (shortcut 384 7 bias 6 6 (Int.add (S16.quick 384 6 7 bias 6 (rvec 228 R)) y4)))))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 384 7 bias 228 R 7 P5 y5 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 7 S14) (Run.add (Run.quickUp 4 ok0) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 7 bias 228 R 6 S15) ok1)) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 228 R 6 S16) ok4))))).finish eq5
#print axioms L0
#print axioms ok5
end
end D4.Seed.PayMassEs11C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs11C31
noncomputable section
open B731 GramMassEs1
def R : List Int := seedRows% 228 G3 V
theorem L0 : rangeOK (walkOK G3 228 V R) 0 17 = true := by decide +kernel
theorem L17 : rangeOK (walkOK G3 228 V R) 17 17 = true := by decide +kernel
theorem L34 : rangeOK (walkOK G3 228 V R) 34 17 = true := by decide +kernel
theorem L51 : rangeOK (walkOK G3 228 V R) 51 17 = true := by decide +kernel
theorem L68 : rangeOK (walkOK G3 228 V R) 68 17 = true := by decide +kernel
theorem L85 : rangeOK (walkOK G3 228 V R) 85 17 = true := by decide +kernel
theorem L102 : rangeOK (walkOK G3 228 V R) 102 17 = true := by decide +kernel
theorem L119 : rangeOK (walkOK G3 228 V R) 119 17 = true := by decide +kernel
theorem L136 : rangeOK (walkOK G3 228 V R) 136 17 = true := by decide +kernel
theorem L153 : rangeOK (walkOK G3 228 V R) 153 17 = true := by decide +kernel
theorem L170 : rangeOK (walkOK G3 228 V R) 170 17 = true := by decide +kernel
theorem L187 : rangeOK (walkOK G3 228 V R) 187 17 = true := by decide +kernel
theorem L204 : rangeOK (walkOK G3 228 V R) 204 17 = true := by decide +kernel
theorem L221 : rangeOK (walkOK G3 228 V R) 221 7 = true := by decide +kernel
def y0 : Int := seedEval% 384 7 5 P0 R
def e0 : Int := (S1.quick 384 6 7 bias 5 (rvec 228 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 7 bias 228 R 5 P0 y0 :=
  (Run.quickSource 384 7 bias 228 R 5 S1).finish eq0
def y1 : Int := seedEval% 384 7 6 P1 R
def e1 : Int := (S3.quick 384 6 7 bias 6 (rvec 228 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 7 bias 228 R 6 P1 y1 :=
  (Run.quickSource 384 7 bias 228 R 6 S3).finish eq1
def y2 : Int := seedEval% 384 7 5 P2 R
def e2 : Int := (S5.quick 384 6 7 bias 5 (rvec 228 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 7 bias 228 R 5 P2 y2 :=
  (Run.quickSource 384 7 bias 228 R 5 S5).finish eq2
def y3 : Int := seedEval% 384 7 3 P3 R
def e3 : Int := (S7.quick 384 6 7 bias 3 (rvec 228 R))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 7 bias 228 R 3 P3 y3 :=
  (Run.quickSource 384 7 bias 228 R 3 S7).finish eq3
def y4 : Int := seedNext% 384 7 5 P4 R [P3] [y3]
def e4 : Int := (Int.add (S9.quick 384 6 7 bias 5 (rvec 228 R)) (shortcut 384 7 bias 6 4 (Int.add (S10.quick 384 6 7 bias 4 (rvec 228 R)) (Int.add (S11.quick 384 6 7 bias 4 (rvec 228 R)) (Int.add (S12.quick 384 6 7 bias 4 (rvec 228 R)) (shortcut 384 7 bias 6 3 y3))))))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 7 bias 228 R 5 P4 y4 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 5 S9) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 228 R 4 S10) (Run.add (Run.quickSource 384 7 bias 228 R 4 S11) (Run.add (Run.quickSource 384 7 bias 228 R 4 S12) (Run.quickUp 6 ok3)))))).finish eq4
def y5 : Int := seedNext% 384 7 6 P5 R [P2,P4] [y2,y4]
def e5 : Int := (Int.add (S14.quick 384 6 7 bias 6 (rvec 228 R)) (Int.add (shortcut 384 7 bias 5 5 y2) (shortcut 384 7 bias 6 5 (Int.add (S15.quick 384 6 7 bias 5 (rvec 228 R)) (Int.add (S16.quick 384 6 7 bias 5 (rvec 228 R)) y4)))))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 384 7 bias 228 R 6 P5 y5 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 6 S14) (Run.add (Run.quickUp 5 ok2) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 228 R 5 S15) (Run.add (Run.quickSource 384 7 bias 228 R 5 S16) ok4))))).finish eq5
def y6 : Int := seedNext% 384 7 7 P6 R [P0,P1,P5] [y0,y1,y5]
def e6 : Int := (Int.add (S18.quick 384 6 7 bias 7 (rvec 228 R)) (Int.add (Int.add (S19.quick 384 6 7 bias 7 (rvec 228 R)) (shortcut 384 7 bias 4 6 (Int.add (S20.quick 384 6 7 bias 6 (rvec 228 R)) (Int.add (S21.quick 384 6 7 bias 6 (rvec 228 R)) (Int.add (S22.quick 384 6 7 bias 6 (rvec 228 R)) (shortcut 384 7 bias 4 5 y0)))))) (Int.add (shortcut 384 7 bias 5 6 (Int.add (S23.quick 384 6 7 bias 6 (rvec 228 R)) y1)) (shortcut 384 7 bias 6 6 (Int.add (S24.quick 384 6 7 bias 6 (rvec 228 R)) y5)))))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 384 7 bias 228 R 7 P6 y6 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 7 S18) (Run.add (Run.add (Run.quickSource 384 7 bias 228 R 7 S19) (Run.quickUp 4 (Run.add (Run.quickSource 384 7 bias 228 R 6 S20) (Run.add (Run.quickSource 384 7 bias 228 R 6 S21) (Run.add (Run.quickSource 384 7 bias 228 R 6 S22) (Run.quickUp 4 ok0)))))) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 7 bias 228 R 6 S23) ok1)) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 228 R 6 S24) ok5))))).finish eq6
#print axioms L0
#print axioms ok6
end
end D4.Seed.PayMassEs11C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs11C32
noncomputable section
open B732 GramMassEs1
def R : List Int := seedRows% 228 G3 V
theorem L0 : rangeOK (walkOK G3 228 V R) 0 17 = true := by decide +kernel
theorem L17 : rangeOK (walkOK G3 228 V R) 17 17 = true := by decide +kernel
theorem L34 : rangeOK (walkOK G3 228 V R) 34 17 = true := by decide +kernel
theorem L51 : rangeOK (walkOK G3 228 V R) 51 17 = true := by decide +kernel
theorem L68 : rangeOK (walkOK G3 228 V R) 68 17 = true := by decide +kernel
theorem L85 : rangeOK (walkOK G3 228 V R) 85 17 = true := by decide +kernel
theorem L102 : rangeOK (walkOK G3 228 V R) 102 17 = true := by decide +kernel
theorem L119 : rangeOK (walkOK G3 228 V R) 119 17 = true := by decide +kernel
theorem L136 : rangeOK (walkOK G3 228 V R) 136 17 = true := by decide +kernel
theorem L153 : rangeOK (walkOK G3 228 V R) 153 17 = true := by decide +kernel
theorem L170 : rangeOK (walkOK G3 228 V R) 170 17 = true := by decide +kernel
theorem L187 : rangeOK (walkOK G3 228 V R) 187 17 = true := by decide +kernel
theorem L204 : rangeOK (walkOK G3 228 V R) 204 17 = true := by decide +kernel
theorem L221 : rangeOK (walkOK G3 228 V R) 221 7 = true := by decide +kernel
def y0 : Int := seedEval% 384 7 5 P0 R
def e0 : Int := (S1.quick 384 6 7 bias 5 (rvec 228 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 7 bias 228 R 5 P0 y0 :=
  (Run.quickSource 384 7 bias 228 R 5 S1).finish eq0
def y1 : Int := seedEval% 384 7 6 P1 R
def e1 : Int := (S3.quick 384 6 7 bias 6 (rvec 228 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 7 bias 228 R 6 P1 y1 :=
  (Run.quickSource 384 7 bias 228 R 6 S3).finish eq1
def y2 : Int := seedEval% 384 7 5 P2 R
def e2 : Int := (S5.quick 384 6 7 bias 5 (rvec 228 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 7 bias 228 R 5 P2 y2 :=
  (Run.quickSource 384 7 bias 228 R 5 S5).finish eq2
def y3 : Int := seedEval% 384 7 3 P3 R
def e3 : Int := (S7.quick 384 6 7 bias 3 (rvec 228 R))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 7 bias 228 R 3 P3 y3 :=
  (Run.quickSource 384 7 bias 228 R 3 S7).finish eq3
def y4 : Int := seedNext% 384 7 5 P4 R [P3] [y3]
def e4 : Int := (Int.add (S9.quick 384 6 7 bias 5 (rvec 228 R)) (shortcut 384 7 bias 6 4 (Int.add (S10.quick 384 6 7 bias 4 (rvec 228 R)) (Int.add (S11.quick 384 6 7 bias 4 (rvec 228 R)) (Int.add (S12.quick 384 6 7 bias 4 (rvec 228 R)) (shortcut 384 7 bias 6 3 y3))))))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 7 bias 228 R 5 P4 y4 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 5 S9) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 228 R 4 S10) (Run.add (Run.quickSource 384 7 bias 228 R 4 S11) (Run.add (Run.quickSource 384 7 bias 228 R 4 S12) (Run.quickUp 6 ok3)))))).finish eq4
def y5 : Int := seedNext% 384 7 6 P5 R [P2,P4] [y2,y4]
def e5 : Int := (Int.add (S14.quick 384 6 7 bias 6 (rvec 228 R)) (Int.add (shortcut 384 7 bias 5 5 y2) (shortcut 384 7 bias 6 5 (Int.add (S15.quick 384 6 7 bias 5 (rvec 228 R)) (Int.add (S16.quick 384 6 7 bias 5 (rvec 228 R)) y4)))))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 384 7 bias 228 R 6 P5 y5 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 6 S14) (Run.add (Run.quickUp 5 ok2) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 228 R 5 S15) (Run.add (Run.quickSource 384 7 bias 228 R 5 S16) ok4))))).finish eq5
def y6 : Int := seedNext% 384 7 7 P6 R [P0,P1,P5] [y0,y1,y5]
def e6 : Int := (Int.add (S18.quick 384 6 7 bias 7 (rvec 228 R)) (Int.add (Int.add (S19.quick 384 6 7 bias 7 (rvec 228 R)) (shortcut 384 7 bias 4 6 (Int.add (S20.quick 384 6 7 bias 6 (rvec 228 R)) (Int.add (S21.quick 384 6 7 bias 6 (rvec 228 R)) (Int.add (S22.quick 384 6 7 bias 6 (rvec 228 R)) (shortcut 384 7 bias 4 5 y0)))))) (Int.add (shortcut 384 7 bias 5 6 (Int.add (S23.quick 384 6 7 bias 6 (rvec 228 R)) y1)) (shortcut 384 7 bias 6 6 (Int.add (S24.quick 384 6 7 bias 6 (rvec 228 R)) y5)))))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 384 7 bias 228 R 7 P6 y6 :=
  (Run.add (Run.quickSource 384 7 bias 228 R 7 S18) (Run.add (Run.add (Run.quickSource 384 7 bias 228 R 7 S19) (Run.quickUp 4 (Run.add (Run.quickSource 384 7 bias 228 R 6 S20) (Run.add (Run.quickSource 384 7 bias 228 R 6 S21) (Run.add (Run.quickSource 384 7 bias 228 R 6 S22) (Run.quickUp 4 ok0)))))) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 7 bias 228 R 6 S23) ok1)) (Run.quickUp 6 (Run.add (Run.quickSource 384 7 bias 228 R 6 S24) ok5))))).finish eq6
#print axioms L0
#print axioms ok6
end
end D4.Seed.PayMassEs11C32
