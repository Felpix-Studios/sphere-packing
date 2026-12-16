import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountGramDataMassOne
import CountSeedBasis800
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne00C00
noncomputable section
open B800 GramMassOne
def R : List Int := seedRows% 195 G0 V
theorem L0 : rangeOK (walkOK G0 195 V R) 0 12 = true := by decide +kernel
theorem L12 : rangeOK (walkOK G0 195 V R) 12 12 = true := by decide +kernel
theorem L24 : rangeOK (walkOK G0 195 V R) 24 12 = true := by decide +kernel
theorem L36 : rangeOK (walkOK G0 195 V R) 36 12 = true := by decide +kernel
theorem L48 : rangeOK (walkOK G0 195 V R) 48 12 = true := by decide +kernel
theorem L60 : rangeOK (walkOK G0 195 V R) 60 12 = true := by decide +kernel
theorem L72 : rangeOK (walkOK G0 195 V R) 72 12 = true := by decide +kernel
theorem L84 : rangeOK (walkOK G0 195 V R) 84 12 = true := by decide +kernel
theorem L96 : rangeOK (walkOK G0 195 V R) 96 12 = true := by decide +kernel
theorem L108 : rangeOK (walkOK G0 195 V R) 108 12 = true := by decide +kernel
theorem L120 : rangeOK (walkOK G0 195 V R) 120 12 = true := by decide +kernel
theorem L132 : rangeOK (walkOK G0 195 V R) 132 12 = true := by decide +kernel
theorem L144 : rangeOK (walkOK G0 195 V R) 144 12 = true := by decide +kernel
theorem L156 : rangeOK (walkOK G0 195 V R) 156 12 = true := by decide +kernel
theorem L168 : rangeOK (walkOK G0 195 V R) 168 12 = true := by decide +kernel
theorem L180 : rangeOK (walkOK G0 195 V R) 180 12 = true := by decide +kernel
theorem L192 : rangeOK (walkOK G0 195 V R) 192 3 = true := by decide +kernel
def y0 : Int := seedEval% 384 8 2 P0 R
def e0 : Int := (S1.quick 384 6 8 bias 2 (rvec 195 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 8 bias 195 R 2 P0 y0 :=
  (Run.quickSource 384 8 bias 195 R 2 S1).finish eq0
def y1 : Int := seedNext% 384 8 7 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 8 bias 7 (rvec 195 R)) (shortcut 384 8 bias 4 6 (Int.add (S4.quick 384 6 8 bias 6 (rvec 195 R)) (Int.add (S5.quick 384 6 8 bias 6 (rvec 195 R)) (Int.add (S6.quick 384 6 8 bias 6 (rvec 195 R)) (shortcut 384 8 bias 4 5 (Int.add (S7.quick 384 6 8 bias 5 (rvec 195 R)) (Int.add (S8.quick 384 6 8 bias 5 (rvec 195 R)) (Int.add (S9.quick 384 6 8 bias 5 (rvec 195 R)) (shortcut 384 8 bias 4 4 (Int.add (S10.quick 384 6 8 bias 4 (rvec 195 R)) (Int.add (S11.quick 384 6 8 bias 4 (rvec 195 R)) (Int.add (S12.quick 384 6 8 bias 4 (rvec 195 R)) (shortcut 384 8 bias 4 3 (Int.add (S13.quick 384 6 8 bias 3 (rvec 195 R)) (Int.add (S14.quick 384 6 8 bias 3 (rvec 195 R)) (Int.add (S15.quick 384 6 8 bias 3 (rvec 195 R)) (shortcut 384 8 bias 4 2 y0))))))))))))))))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 8 bias 195 R 7 P1 y1 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 7 S3) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 195 R 6 S4) (Run.add (Run.quickSource 384 8 bias 195 R 6 S5) (Run.add (Run.quickSource 384 8 bias 195 R 6 S6) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 195 R 5 S7) (Run.add (Run.quickSource 384 8 bias 195 R 5 S8) (Run.add (Run.quickSource 384 8 bias 195 R 5 S9) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 195 R 4 S10) (Run.add (Run.quickSource 384 8 bias 195 R 4 S11) (Run.add (Run.quickSource 384 8 bias 195 R 4 S12) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 195 R 3 S13) (Run.add (Run.quickSource 384 8 bias 195 R 3 S14) (Run.add (Run.quickSource 384 8 bias 195 R 3 S15) (Run.quickUp 4 ok0)))))))))))))))))).finish eq1
def y2 : Int := seedEval% 384 8 5 P2 R
def e2 : Int := (S17.quick 384 6 8 bias 5 (rvec 195 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 8 bias 195 R 5 P2 y2 :=
  (Run.quickSource 384 8 bias 195 R 5 S17).finish eq2
def y3 : Int := seedNext% 384 8 6 P3 R [P2] [y2]
def e3 : Int := (Int.add (S19.quick 384 6 8 bias 6 (rvec 195 R)) (Int.add (S20.quick 384 6 8 bias 6 (rvec 195 R)) (Int.add (S21.quick 384 6 8 bias 6 (rvec 195 R)) (shortcut 384 8 bias 5 5 y2))))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 8 bias 195 R 6 P3 y3 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 6 S19) (Run.add (Run.quickSource 384 8 bias 195 R 6 S20) (Run.add (Run.quickSource 384 8 bias 195 R 6 S21) (Run.quickUp 5 ok2)))).finish eq3
def y4 : Int := seedNext% 384 8 7 P4 R [P3] [y3]
def e4 : Int := (Int.add (S23.quick 384 6 8 bias 7 (rvec 195 R)) (shortcut 384 8 bias 5 6 y3))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 8 bias 195 R 7 P4 y4 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 7 S23) (Run.quickUp 5 ok3)).finish eq4
def y5 : Int := seedEval% 384 8 6 P5 R
def e5 : Int := (S25.quick 384 6 8 bias 6 (rvec 195 R))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 384 8 bias 195 R 6 P5 y5 :=
  (Run.quickSource 384 8 bias 195 R 6 S25).finish eq5
def y6 : Int := seedEval% 384 8 5 P6 R
def e6 : Int := (S27.quick 384 6 8 bias 5 (rvec 195 R))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 384 8 bias 195 R 5 P6 y6 :=
  (Run.quickSource 384 8 bias 195 R 5 S27).finish eq6
def y7 : Int := seedNext% 384 8 6 P7 R [P6] [y6]
def e7 : Int := (Int.add (S29.quick 384 6 8 bias 6 (rvec 195 R)) (Int.add (S30.quick 384 6 8 bias 6 (rvec 195 R)) (Int.add (S31.quick 384 6 8 bias 6 (rvec 195 R)) (shortcut 384 8 bias 5 5 y6))))
theorem eq7 : e7 = y7 := by decide +kernel
theorem ok7 : Run 384 8 bias 195 R 6 P7 y7 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 6 S29) (Run.add (Run.quickSource 384 8 bias 195 R 6 S30) (Run.add (Run.quickSource 384 8 bias 195 R 6 S31) (Run.quickUp 5 ok6)))).finish eq7
def y8 : Int := seedEval% 384 8 5 P8 R
def e8 : Int := (S33.quick 384 6 8 bias 5 (rvec 195 R))
theorem eq8 : e8 = y8 := by decide +kernel
theorem ok8 : Run 384 8 bias 195 R 5 P8 y8 :=
  (Run.quickSource 384 8 bias 195 R 5 S33).finish eq8
def y9 : Int := seedEval% 384 8 4 P9 R
def e9 : Int := (S35.quick 384 6 8 bias 4 (rvec 195 R))
theorem eq9 : e9 = y9 := by decide +kernel
theorem ok9 : Run 384 8 bias 195 R 4 P9 y9 :=
  (Run.quickSource 384 8 bias 195 R 4 S35).finish eq9
def y10 : Int := seedEval% 384 8 3 P10 R
def e10 : Int := (S37.quick 384 6 8 bias 3 (rvec 195 R))
theorem eq10 : e10 = y10 := by decide +kernel
theorem ok10 : Run 384 8 bias 195 R 3 P10 y10 :=
  (Run.quickSource 384 8 bias 195 R 3 S37).finish eq10
def y11 : Int := seedNext% 384 8 4 P11 R [P10] [y10]
def e11 : Int := (Int.add (S39.quick 384 6 8 bias 4 (rvec 195 R)) (Int.add (S40.quick 384 6 8 bias 4 (rvec 195 R)) (Int.add (S41.quick 384 6 8 bias 4 (rvec 195 R)) (shortcut 384 8 bias 6 3 y10))))
theorem eq11 : e11 = y11 := by decide +kernel
theorem ok11 : Run 384 8 bias 195 R 4 P11 y11 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 4 S39) (Run.add (Run.quickSource 384 8 bias 195 R 4 S40) (Run.add (Run.quickSource 384 8 bias 195 R 4 S41) (Run.quickUp 6 ok10)))).finish eq11
def y12 : Int := seedNext% 384 8 6 P12 R [P8,P9,P11] [y8,y9,y11]
def e12 : Int := (Int.add (shortcut 384 8 bias 5 5 (Int.add (S43.quick 384 6 8 bias 5 (rvec 195 R)) y8)) (shortcut 384 8 bias 6 5 (Int.add (S44.quick 384 6 8 bias 5 (rvec 195 R)) (Int.add (S45.quick 384 6 8 bias 5 (rvec 195 R)) (Int.add (shortcut 384 8 bias 5 4 y9) (shortcut 384 8 bias 6 4 y11))))))
theorem eq12 : e12 = y12 := by decide +kernel
theorem ok12 : Run 384 8 bias 195 R 6 P12 y12 :=
  (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 195 R 5 S43) ok8)) (Run.quickUp 6 (Run.add (Run.quickSource 384 8 bias 195 R 5 S44) (Run.add (Run.quickSource 384 8 bias 195 R 5 S45) (Run.add (Run.quickUp 5 ok9) (Run.quickUp 6 ok11)))))).finish eq12
def y13 : Int := seedNext% 384 8 6 P13 R [P12] [y12]
def e13 : Int := (Int.add (S47.quick 384 6 8 bias 6 (rvec 195 R)) (Int.add (S48.quick 384 6 8 bias 6 (rvec 195 R)) y12))
theorem eq13 : e13 = y13 := by decide +kernel
theorem ok13 : Run 384 8 bias 195 R 6 P13 y13 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 6 S47) (Run.add (Run.quickSource 384 8 bias 195 R 6 S48) ok12)).finish eq13
def y14 : Int := seedNext% 384 8 7 P14 R [P5,P7,P13] [y5,y7,y13]
def e14 : Int := (Int.add (S50.quick 384 6 8 bias 7 (rvec 195 R)) (Int.add (Int.add (S51.quick 384 6 8 bias 7 (rvec 195 R)) (shortcut 384 8 bias 4 6 y5)) (Int.add (shortcut 384 8 bias 5 6 y7) (shortcut 384 8 bias 6 6 y13))))
theorem eq14 : e14 = y14 := by decide +kernel
theorem ok14 : Run 384 8 bias 195 R 7 P14 y14 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 7 S50) (Run.add (Run.add (Run.quickSource 384 8 bias 195 R 7 S51) (Run.quickUp 4 ok5)) (Run.add (Run.quickUp 5 ok7) (Run.quickUp 6 ok13)))).finish eq14
def y15 : Int := seedNext% 384 8 8 P15 R [P4,P14] [y4,y14]
def e15 : Int := (Int.add (shortcut 384 8 bias 5 7 (Int.add (S53.quick 384 6 8 bias 7 (rvec 195 R)) (Int.add (S54.quick 384 6 8 bias 7 (rvec 195 R)) y4))) (shortcut 384 8 bias 6 7 y14))
theorem eq15 : e15 = y15 := by decide +kernel
theorem ok15 : Run 384 8 bias 195 R 8 P15 y15 :=
  (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 195 R 7 S53) (Run.add (Run.quickSource 384 8 bias 195 R 7 S54) ok4))) (Run.quickUp 6 ok14)).finish eq15
def y16 : Int := seedNext% 384 8 8 P16 R [P1,P15] [y1,y15]
def e16 : Int := (Int.add (S56.quick 384 6 8 bias 8 (rvec 195 R)) (Int.add (Int.add (S57.quick 384 6 8 bias 8 (rvec 195 R)) (shortcut 384 8 bias 4 7 (Int.add (S58.quick 384 6 8 bias 7 (rvec 195 R)) (Int.add (S59.quick 384 6 8 bias 7 (rvec 195 R)) y1)))) y15))
theorem eq16 : e16 = y16 := by decide +kernel
theorem ok16 : Run 384 8 bias 195 R 8 P16 y16 :=
  (Run.add (Run.quickSource 384 8 bias 195 R 8 S56) (Run.add (Run.add (Run.quickSource 384 8 bias 195 R 8 S57) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 195 R 7 S58) (Run.add (Run.quickSource 384 8 bias 195 R 7 S59) ok1)))) ok15)).finish eq16
#print axioms L0
#print axioms ok16
end
end D4.Seed.PayMassOne00C00
