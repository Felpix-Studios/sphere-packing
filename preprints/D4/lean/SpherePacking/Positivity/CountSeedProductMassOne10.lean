import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountGramDataMassOne
import CountSeedBasis810
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne10C10
noncomputable section
open B810 GramMassOne
def R : List Int := seedRows% 103 G1 V
theorem L0 : rangeOK (walkOK G1 103 V R) 0 12 = true := by decide +kernel
theorem L12 : rangeOK (walkOK G1 103 V R) 12 12 = true := by decide +kernel
theorem L24 : rangeOK (walkOK G1 103 V R) 24 12 = true := by decide +kernel
theorem L36 : rangeOK (walkOK G1 103 V R) 36 12 = true := by decide +kernel
theorem L48 : rangeOK (walkOK G1 103 V R) 48 12 = true := by decide +kernel
theorem L60 : rangeOK (walkOK G1 103 V R) 60 12 = true := by decide +kernel
theorem L72 : rangeOK (walkOK G1 103 V R) 72 12 = true := by decide +kernel
theorem L84 : rangeOK (walkOK G1 103 V R) 84 12 = true := by decide +kernel
theorem L96 : rangeOK (walkOK G1 103 V R) 96 7 = true := by decide +kernel
def y0 : Int := seedEval% 384 8 7 P0 R
def e0 : Int := (S1.quick 384 6 8 bias 7 (rvec 103 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 8 bias 103 R 7 P0 y0 :=
  (Run.quickSource 384 8 bias 103 R 7 S1).finish eq0
def y1 : Int := seedEval% 384 8 4 P1 R
def e1 : Int := (S3.quick 384 6 8 bias 4 (rvec 103 R))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 8 bias 103 R 4 P1 y1 :=
  (Run.quickSource 384 8 bias 103 R 4 S3).finish eq1
def y2 : Int := seedNext% 384 8 6 P2 R [P1] [y1]
def e2 : Int := (Int.add (S5.quick 384 6 8 bias 6 (rvec 103 R)) (Int.add (S6.quick 384 6 8 bias 6 (rvec 103 R)) (shortcut 384 8 bias 5 5 (Int.add (S7.quick 384 6 8 bias 5 (rvec 103 R)) (Int.add (S8.quick 384 6 8 bias 5 (rvec 103 R)) (Int.add (S9.quick 384 6 8 bias 5 (rvec 103 R)) (shortcut 384 8 bias 5 4 y1)))))))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 8 bias 103 R 6 P2 y2 :=
  (Run.add (Run.quickSource 384 8 bias 103 R 6 S5) (Run.add (Run.quickSource 384 8 bias 103 R 6 S6) (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 103 R 5 S7) (Run.add (Run.quickSource 384 8 bias 103 R 5 S8) (Run.add (Run.quickSource 384 8 bias 103 R 5 S9) (Run.quickUp 5 ok1))))))).finish eq2
def y3 : Int := seedNext% 384 8 7 P3 R [P2] [y2]
def e3 : Int := (Int.add (S11.quick 384 6 8 bias 7 (rvec 103 R)) (shortcut 384 8 bias 5 6 (Int.add (S12.quick 384 6 8 bias 6 (rvec 103 R)) y2)))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 8 bias 103 R 7 P3 y3 :=
  (Run.add (Run.quickSource 384 8 bias 103 R 7 S11) (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 103 R 6 S12) ok2))).finish eq3
def y4 : Int := seedEval% 384 8 6 P4 R
def e4 : Int := (S14.quick 384 6 8 bias 6 (rvec 103 R))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 8 bias 103 R 6 P4 y4 :=
  (Run.quickSource 384 8 bias 103 R 6 S14).finish eq4
def y5 : Int := seedEval% 384 8 4 P5 R
def e5 : Int := (S16.quick 384 6 8 bias 4 (rvec 103 R))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 384 8 bias 103 R 4 P5 y5 :=
  (Run.quickSource 384 8 bias 103 R 4 S16).finish eq5
def y6 : Int := seedNext% 384 8 6 P6 R [P5] [y5]
def e6 : Int := (Int.add (S18.quick 384 6 8 bias 6 (rvec 103 R)) (Int.add (S19.quick 384 6 8 bias 6 (rvec 103 R)) (shortcut 384 8 bias 5 5 (Int.add (S20.quick 384 6 8 bias 5 (rvec 103 R)) (Int.add (S21.quick 384 6 8 bias 5 (rvec 103 R)) (Int.add (S22.quick 384 6 8 bias 5 (rvec 103 R)) (shortcut 384 8 bias 5 4 y5)))))))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 384 8 bias 103 R 6 P6 y6 :=
  (Run.add (Run.quickSource 384 8 bias 103 R 6 S18) (Run.add (Run.quickSource 384 8 bias 103 R 6 S19) (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 103 R 5 S20) (Run.add (Run.quickSource 384 8 bias 103 R 5 S21) (Run.add (Run.quickSource 384 8 bias 103 R 5 S22) (Run.quickUp 5 ok5))))))).finish eq6
def y7 : Int := seedEval% 384 8 6 P7 R
def e7 : Int := (S24.quick 384 6 8 bias 6 (rvec 103 R))
theorem eq7 : e7 = y7 := by decide +kernel
theorem ok7 : Run 384 8 bias 103 R 6 P7 y7 :=
  (Run.quickSource 384 8 bias 103 R 6 S24).finish eq7
def y8 : Int := seedEval% 384 8 4 P8 R
def e8 : Int := (S26.quick 384 6 8 bias 4 (rvec 103 R))
theorem eq8 : e8 = y8 := by decide +kernel
theorem ok8 : Run 384 8 bias 103 R 4 P8 y8 :=
  (Run.quickSource 384 8 bias 103 R 4 S26).finish eq8
def y9 : Int := seedNext% 384 8 5 P9 R [P8] [y8]
def e9 : Int := (Int.add (S28.quick 384 6 8 bias 5 (rvec 103 R)) (Int.add (S29.quick 384 6 8 bias 5 (rvec 103 R)) (Int.add (S30.quick 384 6 8 bias 5 (rvec 103 R)) (shortcut 384 8 bias 6 4 y8))))
theorem eq9 : e9 = y9 := by decide +kernel
theorem ok9 : Run 384 8 bias 103 R 5 P9 y9 :=
  (Run.add (Run.quickSource 384 8 bias 103 R 5 S28) (Run.add (Run.quickSource 384 8 bias 103 R 5 S29) (Run.add (Run.quickSource 384 8 bias 103 R 5 S30) (Run.quickUp 6 ok8)))).finish eq9
def y10 : Int := seedNext% 384 8 6 P10 R [P7,P9] [y7,y9]
def e10 : Int := (Int.add (S32.quick 384 6 8 bias 6 (rvec 103 R)) (Int.add (S33.quick 384 6 8 bias 6 (rvec 103 R)) (Int.add y7 (shortcut 384 8 bias 6 5 y9))))
theorem eq10 : e10 = y10 := by decide +kernel
theorem ok10 : Run 384 8 bias 103 R 6 P10 y10 :=
  (Run.add (Run.quickSource 384 8 bias 103 R 6 S32) (Run.add (Run.quickSource 384 8 bias 103 R 6 S33) (Run.add ok7 (Run.quickUp 6 ok9)))).finish eq10
def y11 : Int := seedNext% 384 8 7 P11 R [P4,P6,P10] [y4,y6,y10]
def e11 : Int := (Int.add (S35.quick 384 6 8 bias 7 (rvec 103 R)) (Int.add (shortcut 384 8 bias 4 6 y4) (Int.add (shortcut 384 8 bias 5 6 (Int.add (S36.quick 384 6 8 bias 6 (rvec 103 R)) y6)) (shortcut 384 8 bias 6 6 y10))))
theorem eq11 : e11 = y11 := by decide +kernel
theorem ok11 : Run 384 8 bias 103 R 7 P11 y11 :=
  (Run.add (Run.quickSource 384 8 bias 103 R 7 S35) (Run.add (Run.quickUp 4 ok4) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 103 R 6 S36) ok6)) (Run.quickUp 6 ok10)))).finish eq11
def y12 : Int := seedNext% 384 8 8 P12 R [P3,P11] [y3,y11]
def e12 : Int := (Int.add (shortcut 384 8 bias 5 7 (Int.add (S38.quick 384 6 8 bias 7 (rvec 103 R)) (Int.add (S39.quick 384 6 8 bias 7 (rvec 103 R)) y3))) (shortcut 384 8 bias 6 7 y11))
theorem eq12 : e12 = y12 := by decide +kernel
theorem ok12 : Run 384 8 bias 103 R 8 P12 y12 :=
  (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 103 R 7 S38) (Run.add (Run.quickSource 384 8 bias 103 R 7 S39) ok3))) (Run.quickUp 6 ok11)).finish eq12
def y13 : Int := seedNext% 384 8 8 P13 R [P0,P12] [y0,y12]
def e13 : Int := (Int.add (S41.quick 384 6 8 bias 8 (rvec 103 R)) (Int.add (shortcut 384 8 bias 4 7 (Int.add (S42.quick 384 6 8 bias 7 (rvec 103 R)) (Int.add (S43.quick 384 6 8 bias 7 (rvec 103 R)) y0))) y12))
theorem eq13 : e13 = y13 := by decide +kernel
theorem ok13 : Run 384 8 bias 103 R 8 P13 y13 :=
  (Run.add (Run.quickSource 384 8 bias 103 R 8 S41) (Run.add (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 103 R 7 S42) (Run.add (Run.quickSource 384 8 bias 103 R 7 S43) ok0))) ok12)).finish eq13
#print axioms L0
#print axioms ok13
end
end D4.Seed.PayMassOne10C10
