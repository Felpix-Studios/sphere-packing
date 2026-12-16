import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountGramDataMassOne
import CountSeedBasis842
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne42C42
noncomputable section
open B842 GramMassOne
def R : List Int := seedRows% 312 G4 V
theorem L0 : rangeOK (walkOK G4 312 V R) 0 7 = true := by decide +kernel
theorem L7 : rangeOK (walkOK G4 312 V R) 7 7 = true := by decide +kernel
theorem L14 : rangeOK (walkOK G4 312 V R) 14 7 = true := by decide +kernel
theorem L21 : rangeOK (walkOK G4 312 V R) 21 7 = true := by decide +kernel
theorem L28 : rangeOK (walkOK G4 312 V R) 28 7 = true := by decide +kernel
theorem L35 : rangeOK (walkOK G4 312 V R) 35 7 = true := by decide +kernel
theorem L42 : rangeOK (walkOK G4 312 V R) 42 7 = true := by decide +kernel
theorem L49 : rangeOK (walkOK G4 312 V R) 49 7 = true := by decide +kernel
theorem L56 : rangeOK (walkOK G4 312 V R) 56 7 = true := by decide +kernel
theorem L63 : rangeOK (walkOK G4 312 V R) 63 7 = true := by decide +kernel
theorem L70 : rangeOK (walkOK G4 312 V R) 70 7 = true := by decide +kernel
theorem L77 : rangeOK (walkOK G4 312 V R) 77 7 = true := by decide +kernel
theorem L84 : rangeOK (walkOK G4 312 V R) 84 7 = true := by decide +kernel
theorem L91 : rangeOK (walkOK G4 312 V R) 91 7 = true := by decide +kernel
theorem L98 : rangeOK (walkOK G4 312 V R) 98 7 = true := by decide +kernel
theorem L105 : rangeOK (walkOK G4 312 V R) 105 7 = true := by decide +kernel
theorem L112 : rangeOK (walkOK G4 312 V R) 112 7 = true := by decide +kernel
theorem L119 : rangeOK (walkOK G4 312 V R) 119 7 = true := by decide +kernel
theorem L126 : rangeOK (walkOK G4 312 V R) 126 7 = true := by decide +kernel
theorem L133 : rangeOK (walkOK G4 312 V R) 133 7 = true := by decide +kernel
theorem L140 : rangeOK (walkOK G4 312 V R) 140 7 = true := by decide +kernel
theorem L147 : rangeOK (walkOK G4 312 V R) 147 7 = true := by decide +kernel
theorem L154 : rangeOK (walkOK G4 312 V R) 154 7 = true := by decide +kernel
theorem L161 : rangeOK (walkOK G4 312 V R) 161 7 = true := by decide +kernel
theorem L168 : rangeOK (walkOK G4 312 V R) 168 7 = true := by decide +kernel
theorem L175 : rangeOK (walkOK G4 312 V R) 175 7 = true := by decide +kernel
theorem L182 : rangeOK (walkOK G4 312 V R) 182 7 = true := by decide +kernel
theorem L189 : rangeOK (walkOK G4 312 V R) 189 7 = true := by decide +kernel
theorem L196 : rangeOK (walkOK G4 312 V R) 196 7 = true := by decide +kernel
theorem L203 : rangeOK (walkOK G4 312 V R) 203 7 = true := by decide +kernel
theorem L210 : rangeOK (walkOK G4 312 V R) 210 7 = true := by decide +kernel
theorem L217 : rangeOK (walkOK G4 312 V R) 217 7 = true := by decide +kernel
theorem L224 : rangeOK (walkOK G4 312 V R) 224 7 = true := by decide +kernel
theorem L231 : rangeOK (walkOK G4 312 V R) 231 7 = true := by decide +kernel
theorem L238 : rangeOK (walkOK G4 312 V R) 238 7 = true := by decide +kernel
theorem L245 : rangeOK (walkOK G4 312 V R) 245 7 = true := by decide +kernel
theorem L252 : rangeOK (walkOK G4 312 V R) 252 7 = true := by decide +kernel
theorem L259 : rangeOK (walkOK G4 312 V R) 259 7 = true := by decide +kernel
theorem L266 : rangeOK (walkOK G4 312 V R) 266 7 = true := by decide +kernel
theorem L273 : rangeOK (walkOK G4 312 V R) 273 7 = true := by decide +kernel
theorem L280 : rangeOK (walkOK G4 312 V R) 280 7 = true := by decide +kernel
theorem L287 : rangeOK (walkOK G4 312 V R) 287 7 = true := by decide +kernel
theorem L294 : rangeOK (walkOK G4 312 V R) 294 7 = true := by decide +kernel
theorem L301 : rangeOK (walkOK G4 312 V R) 301 7 = true := by decide +kernel
theorem L308 : rangeOK (walkOK G4 312 V R) 308 4 = true := by decide +kernel
def y0 : Int := seedEval% 384 8 3 P0 R
def e0 : Int := (S1.quick 384 6 8 bias 3 (rvec 312 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 8 bias 312 R 3 P0 y0 :=
  (Run.quickSource 384 8 bias 312 R 3 S1).finish eq0
def y1 : Int := seedNext% 384 8 7 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 8 bias 7 (rvec 312 R)) (shortcut 384 8 bias 4 6 (Int.add (S4.quick 384 6 8 bias 6 (rvec 312 R)) (Int.add (S5.quick 384 6 8 bias 6 (rvec 312 R)) (Int.add (S6.quick 384 6 8 bias 6 (rvec 312 R)) (shortcut 384 8 bias 4 5 (Int.add (S7.quick 384 6 8 bias 5 (rvec 312 R)) (Int.add (S8.quick 384 6 8 bias 5 (rvec 312 R)) (Int.add (S9.quick 384 6 8 bias 5 (rvec 312 R)) (shortcut 384 8 bias 4 4 (Int.add (S10.quick 384 6 8 bias 4 (rvec 312 R)) (Int.add (S11.quick 384 6 8 bias 4 (rvec 312 R)) (Int.add (S12.quick 384 6 8 bias 4 (rvec 312 R)) (shortcut 384 8 bias 4 3 y0))))))))))))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 8 bias 312 R 7 P1 y1 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 7 S3) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 312 R 6 S4) (Run.add (Run.quickSource 384 8 bias 312 R 6 S5) (Run.add (Run.quickSource 384 8 bias 312 R 6 S6) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 312 R 5 S7) (Run.add (Run.quickSource 384 8 bias 312 R 5 S8) (Run.add (Run.quickSource 384 8 bias 312 R 5 S9) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 312 R 4 S10) (Run.add (Run.quickSource 384 8 bias 312 R 4 S11) (Run.add (Run.quickSource 384 8 bias 312 R 4 S12) (Run.quickUp 4 ok0)))))))))))))).finish eq1
def y2 : Int := seedEval% 384 8 5 P2 R
def e2 : Int := (S14.quick 384 6 8 bias 5 (rvec 312 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 8 bias 312 R 5 P2 y2 :=
  (Run.quickSource 384 8 bias 312 R 5 S14).finish eq2
def y3 : Int := seedNext% 384 8 6 P3 R [P2] [y2]
def e3 : Int := (Int.add (S16.quick 384 6 8 bias 6 (rvec 312 R)) (Int.add (S17.quick 384 6 8 bias 6 (rvec 312 R)) (Int.add (S18.quick 384 6 8 bias 6 (rvec 312 R)) (shortcut 384 8 bias 5 5 y2))))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 8 bias 312 R 6 P3 y3 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 6 S16) (Run.add (Run.quickSource 384 8 bias 312 R 6 S17) (Run.add (Run.quickSource 384 8 bias 312 R 6 S18) (Run.quickUp 5 ok2)))).finish eq3
def y4 : Int := seedNext% 384 8 7 P4 R [P3] [y3]
def e4 : Int := (Int.add (S20.quick 384 6 8 bias 7 (rvec 312 R)) (shortcut 384 8 bias 5 6 y3))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 8 bias 312 R 7 P4 y4 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 7 S20) (Run.quickUp 5 ok3)).finish eq4
def y5 : Int := seedEval% 384 8 6 P5 R
def e5 : Int := (S22.quick 384 6 8 bias 6 (rvec 312 R))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 384 8 bias 312 R 6 P5 y5 :=
  (Run.quickSource 384 8 bias 312 R 6 S22).finish eq5
def y6 : Int := seedEval% 384 8 5 P6 R
def e6 : Int := (S24.quick 384 6 8 bias 5 (rvec 312 R))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 384 8 bias 312 R 5 P6 y6 :=
  (Run.quickSource 384 8 bias 312 R 5 S24).finish eq6
def y7 : Int := seedNext% 384 8 6 P7 R [P6] [y6]
def e7 : Int := (Int.add (S26.quick 384 6 8 bias 6 (rvec 312 R)) (Int.add (S27.quick 384 6 8 bias 6 (rvec 312 R)) (Int.add (S28.quick 384 6 8 bias 6 (rvec 312 R)) (shortcut 384 8 bias 5 5 y6))))
theorem eq7 : e7 = y7 := by decide +kernel
theorem ok7 : Run 384 8 bias 312 R 6 P7 y7 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 6 S26) (Run.add (Run.quickSource 384 8 bias 312 R 6 S27) (Run.add (Run.quickSource 384 8 bias 312 R 6 S28) (Run.quickUp 5 ok6)))).finish eq7
def y8 : Int := seedEval% 384 8 5 P8 R
def e8 : Int := (S30.quick 384 6 8 bias 5 (rvec 312 R))
theorem eq8 : e8 = y8 := by decide +kernel
theorem ok8 : Run 384 8 bias 312 R 5 P8 y8 :=
  (Run.quickSource 384 8 bias 312 R 5 S30).finish eq8
def y9 : Int := seedEval% 384 8 2 P9 R
def e9 : Int := (S32.quick 384 6 8 bias 2 (rvec 312 R))
theorem eq9 : e9 = y9 := by decide +kernel
theorem ok9 : Run 384 8 bias 312 R 2 P9 y9 :=
  (Run.quickSource 384 8 bias 312 R 2 S32).finish eq9
def y10 : Int := seedNext% 384 8 5 P10 R [P9] [y9]
def e10 : Int := (Int.add (S34.quick 384 6 8 bias 5 (rvec 312 R)) (shortcut 384 8 bias 5 4 (Int.add (S35.quick 384 6 8 bias 4 (rvec 312 R)) (Int.add (S36.quick 384 6 8 bias 4 (rvec 312 R)) (Int.add (S37.quick 384 6 8 bias 4 (rvec 312 R)) (shortcut 384 8 bias 5 3 (Int.add (S38.quick 384 6 8 bias 3 (rvec 312 R)) (Int.add (S39.quick 384 6 8 bias 3 (rvec 312 R)) (Int.add (S40.quick 384 6 8 bias 3 (rvec 312 R)) (shortcut 384 8 bias 5 2 y9))))))))))
theorem eq10 : e10 = y10 := by decide +kernel
theorem ok10 : Run 384 8 bias 312 R 5 P10 y10 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 5 S34) (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 312 R 4 S35) (Run.add (Run.quickSource 384 8 bias 312 R 4 S36) (Run.add (Run.quickSource 384 8 bias 312 R 4 S37) (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 312 R 3 S38) (Run.add (Run.quickSource 384 8 bias 312 R 3 S39) (Run.add (Run.quickSource 384 8 bias 312 R 3 S40) (Run.quickUp 5 ok9)))))))))).finish eq10
def y11 : Int := seedEval% 384 8 5 P11 R
def e11 : Int := (S42.quick 384 6 8 bias 5 (rvec 312 R))
theorem eq11 : e11 = y11 := by decide +kernel
theorem ok11 : Run 384 8 bias 312 R 5 P11 y11 :=
  (Run.quickSource 384 8 bias 312 R 5 S42).finish eq11
def y12 : Int := seedEval% 384 8 3 P12 R
def e12 : Int := (S44.quick 384 6 8 bias 3 (rvec 312 R))
theorem eq12 : e12 = y12 := by decide +kernel
theorem ok12 : Run 384 8 bias 312 R 3 P12 y12 :=
  (Run.quickSource 384 8 bias 312 R 3 S44).finish eq12
def y13 : Int := seedNext% 384 8 4 P13 R [P12] [y12]
def e13 : Int := (Int.add (S46.quick 384 6 8 bias 4 (rvec 312 R)) (Int.add (S47.quick 384 6 8 bias 4 (rvec 312 R)) (shortcut 384 8 bias 6 3 y12)))
theorem eq13 : e13 = y13 := by decide +kernel
theorem ok13 : Run 384 8 bias 312 R 4 P13 y13 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 4 S46) (Run.add (Run.quickSource 384 8 bias 312 R 4 S47) (Run.quickUp 6 ok12))).finish eq13
def y14 : Int := seedNext% 384 8 5 P14 R [P11,P13] [y11,y13]
def e14 : Int := (Int.add (S49.quick 384 6 8 bias 5 (rvec 312 R)) (Int.add (S50.quick 384 6 8 bias 5 (rvec 312 R)) (Int.add y11 (shortcut 384 8 bias 6 4 (Int.add (S51.quick 384 6 8 bias 4 (rvec 312 R)) y13)))))
theorem eq14 : e14 = y14 := by decide +kernel
theorem ok14 : Run 384 8 bias 312 R 5 P14 y14 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 5 S49) (Run.add (Run.quickSource 384 8 bias 312 R 5 S50) (Run.add ok11 (Run.quickUp 6 (Run.add (Run.quickSource 384 8 bias 312 R 4 S51) ok13))))).finish eq14
def y15 : Int := seedNext% 384 8 6 P15 R [P8,P10,P14] [y8,y10,y14]
def e15 : Int := (Int.add (S53.quick 384 6 8 bias 6 (rvec 312 R)) (Int.add (shortcut 384 8 bias 4 5 y8) (Int.add (shortcut 384 8 bias 5 5 (Int.add (S54.quick 384 6 8 bias 5 (rvec 312 R)) (Int.add (S55.quick 384 6 8 bias 5 (rvec 312 R)) y10))) (shortcut 384 8 bias 6 5 y14))))
theorem eq15 : e15 = y15 := by decide +kernel
theorem ok15 : Run 384 8 bias 312 R 6 P15 y15 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 6 S53) (Run.add (Run.quickUp 4 ok8) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 312 R 5 S54) (Run.add (Run.quickSource 384 8 bias 312 R 5 S55) ok10))) (Run.quickUp 6 ok14)))).finish eq15
def y16 : Int := seedNext% 384 8 7 P16 R [P5,P7,P15] [y5,y7,y15]
def e16 : Int := (Int.add (S57.quick 384 6 8 bias 7 (rvec 312 R)) (Int.add (shortcut 384 8 bias 4 6 y5) (Int.add (shortcut 384 8 bias 5 6 y7) (shortcut 384 8 bias 6 6 y15))))
theorem eq16 : e16 = y16 := by decide +kernel
theorem ok16 : Run 384 8 bias 312 R 7 P16 y16 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 7 S57) (Run.add (Run.quickUp 4 ok5) (Run.add (Run.quickUp 5 ok7) (Run.quickUp 6 ok15)))).finish eq16
def y17 : Int := seedNext% 384 8 8 P17 R [P4,P16] [y4,y16]
def e17 : Int := (Int.add (shortcut 384 8 bias 5 7 (Int.add (S59.quick 384 6 8 bias 7 (rvec 312 R)) (Int.add (S60.quick 384 6 8 bias 7 (rvec 312 R)) y4))) (shortcut 384 8 bias 6 7 y16))
theorem eq17 : e17 = y17 := by decide +kernel
theorem ok17 : Run 384 8 bias 312 R 8 P17 y17 :=
  (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 312 R 7 S59) (Run.add (Run.quickSource 384 8 bias 312 R 7 S60) ok4))) (Run.quickUp 6 ok16)).finish eq17
def y18 : Int := seedNext% 384 8 8 P18 R [P1,P17] [y1,y17]
def e18 : Int := (Int.add (S62.quick 384 6 8 bias 8 (rvec 312 R)) (Int.add (shortcut 384 8 bias 4 7 (Int.add (S63.quick 384 6 8 bias 7 (rvec 312 R)) (Int.add (S64.quick 384 6 8 bias 7 (rvec 312 R)) y1))) y17))
theorem eq18 : e18 = y18 := by decide +kernel
theorem ok18 : Run 384 8 bias 312 R 8 P18 y18 :=
  (Run.add (Run.quickSource 384 8 bias 312 R 8 S62) (Run.add (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 312 R 7 S63) (Run.add (Run.quickSource 384 8 bias 312 R 7 S64) ok1))) ok17)).finish eq18
#print axioms L0
#print axioms ok18
end
end D4.Seed.PayMassOne42C42
