import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountGramDataMassOne
import CountSeedBasis821
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassOne21C21
noncomputable section
open B821 GramMassOne
def R : List Int := seedRows% 292 G2 V
theorem L0 : rangeOK (walkOK G2 292 V R) 0 8 = true := by decide +kernel
theorem L8 : rangeOK (walkOK G2 292 V R) 8 8 = true := by decide +kernel
theorem L16 : rangeOK (walkOK G2 292 V R) 16 8 = true := by decide +kernel
theorem L24 : rangeOK (walkOK G2 292 V R) 24 8 = true := by decide +kernel
theorem L32 : rangeOK (walkOK G2 292 V R) 32 8 = true := by decide +kernel
theorem L40 : rangeOK (walkOK G2 292 V R) 40 8 = true := by decide +kernel
theorem L48 : rangeOK (walkOK G2 292 V R) 48 8 = true := by decide +kernel
theorem L56 : rangeOK (walkOK G2 292 V R) 56 8 = true := by decide +kernel
theorem L64 : rangeOK (walkOK G2 292 V R) 64 8 = true := by decide +kernel
theorem L72 : rangeOK (walkOK G2 292 V R) 72 8 = true := by decide +kernel
theorem L80 : rangeOK (walkOK G2 292 V R) 80 8 = true := by decide +kernel
theorem L88 : rangeOK (walkOK G2 292 V R) 88 8 = true := by decide +kernel
theorem L96 : rangeOK (walkOK G2 292 V R) 96 8 = true := by decide +kernel
theorem L104 : rangeOK (walkOK G2 292 V R) 104 8 = true := by decide +kernel
theorem L112 : rangeOK (walkOK G2 292 V R) 112 8 = true := by decide +kernel
theorem L120 : rangeOK (walkOK G2 292 V R) 120 8 = true := by decide +kernel
theorem L128 : rangeOK (walkOK G2 292 V R) 128 8 = true := by decide +kernel
theorem L136 : rangeOK (walkOK G2 292 V R) 136 8 = true := by decide +kernel
theorem L144 : rangeOK (walkOK G2 292 V R) 144 8 = true := by decide +kernel
theorem L152 : rangeOK (walkOK G2 292 V R) 152 8 = true := by decide +kernel
theorem L160 : rangeOK (walkOK G2 292 V R) 160 8 = true := by decide +kernel
theorem L168 : rangeOK (walkOK G2 292 V R) 168 8 = true := by decide +kernel
theorem L176 : rangeOK (walkOK G2 292 V R) 176 8 = true := by decide +kernel
theorem L184 : rangeOK (walkOK G2 292 V R) 184 8 = true := by decide +kernel
theorem L192 : rangeOK (walkOK G2 292 V R) 192 8 = true := by decide +kernel
theorem L200 : rangeOK (walkOK G2 292 V R) 200 8 = true := by decide +kernel
theorem L208 : rangeOK (walkOK G2 292 V R) 208 8 = true := by decide +kernel
theorem L216 : rangeOK (walkOK G2 292 V R) 216 8 = true := by decide +kernel
theorem L224 : rangeOK (walkOK G2 292 V R) 224 8 = true := by decide +kernel
theorem L232 : rangeOK (walkOK G2 292 V R) 232 8 = true := by decide +kernel
theorem L240 : rangeOK (walkOK G2 292 V R) 240 8 = true := by decide +kernel
theorem L248 : rangeOK (walkOK G2 292 V R) 248 8 = true := by decide +kernel
theorem L256 : rangeOK (walkOK G2 292 V R) 256 8 = true := by decide +kernel
theorem L264 : rangeOK (walkOK G2 292 V R) 264 8 = true := by decide +kernel
theorem L272 : rangeOK (walkOK G2 292 V R) 272 8 = true := by decide +kernel
theorem L280 : rangeOK (walkOK G2 292 V R) 280 8 = true := by decide +kernel
theorem L288 : rangeOK (walkOK G2 292 V R) 288 4 = true := by decide +kernel
def y0 : Int := seedEval% 384 8 3 P0 R
def e0 : Int := (S1.quick 384 6 8 bias 3 (rvec 292 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 8 bias 292 R 3 P0 y0 :=
  (Run.quickSource 384 8 bias 292 R 3 S1).finish eq0
def y1 : Int := seedNext% 384 8 7 P1 R [P0] [y0]
def e1 : Int := (Int.add (S3.quick 384 6 8 bias 7 (rvec 292 R)) (shortcut 384 8 bias 4 6 (Int.add (S4.quick 384 6 8 bias 6 (rvec 292 R)) (Int.add (S5.quick 384 6 8 bias 6 (rvec 292 R)) (Int.add (S6.quick 384 6 8 bias 6 (rvec 292 R)) (shortcut 384 8 bias 4 5 (Int.add (S7.quick 384 6 8 bias 5 (rvec 292 R)) (Int.add (S8.quick 384 6 8 bias 5 (rvec 292 R)) (Int.add (S9.quick 384 6 8 bias 5 (rvec 292 R)) (shortcut 384 8 bias 4 4 (Int.add (S10.quick 384 6 8 bias 4 (rvec 292 R)) (Int.add (S11.quick 384 6 8 bias 4 (rvec 292 R)) (Int.add (S12.quick 384 6 8 bias 4 (rvec 292 R)) (shortcut 384 8 bias 4 3 y0))))))))))))))
theorem eq1 : e1 = y1 := by decide +kernel
theorem ok1 : Run 384 8 bias 292 R 7 P1 y1 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 7 S3) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 292 R 6 S4) (Run.add (Run.quickSource 384 8 bias 292 R 6 S5) (Run.add (Run.quickSource 384 8 bias 292 R 6 S6) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 292 R 5 S7) (Run.add (Run.quickSource 384 8 bias 292 R 5 S8) (Run.add (Run.quickSource 384 8 bias 292 R 5 S9) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 292 R 4 S10) (Run.add (Run.quickSource 384 8 bias 292 R 4 S11) (Run.add (Run.quickSource 384 8 bias 292 R 4 S12) (Run.quickUp 4 ok0)))))))))))))).finish eq1
def y2 : Int := seedEval% 384 8 5 P2 R
def e2 : Int := (S14.quick 384 6 8 bias 5 (rvec 292 R))
theorem eq2 : e2 = y2 := by decide +kernel
theorem ok2 : Run 384 8 bias 292 R 5 P2 y2 :=
  (Run.quickSource 384 8 bias 292 R 5 S14).finish eq2
def y3 : Int := seedNext% 384 8 6 P3 R [P2] [y2]
def e3 : Int := (Int.add (S16.quick 384 6 8 bias 6 (rvec 292 R)) (Int.add (S17.quick 384 6 8 bias 6 (rvec 292 R)) (Int.add (S18.quick 384 6 8 bias 6 (rvec 292 R)) (shortcut 384 8 bias 5 5 y2))))
theorem eq3 : e3 = y3 := by decide +kernel
theorem ok3 : Run 384 8 bias 292 R 6 P3 y3 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 6 S16) (Run.add (Run.quickSource 384 8 bias 292 R 6 S17) (Run.add (Run.quickSource 384 8 bias 292 R 6 S18) (Run.quickUp 5 ok2)))).finish eq3
def y4 : Int := seedNext% 384 8 7 P4 R [P3] [y3]
def e4 : Int := (Int.add (S20.quick 384 6 8 bias 7 (rvec 292 R)) (shortcut 384 8 bias 5 6 y3))
theorem eq4 : e4 = y4 := by decide +kernel
theorem ok4 : Run 384 8 bias 292 R 7 P4 y4 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 7 S20) (Run.quickUp 5 ok3)).finish eq4
def y5 : Int := seedEval% 384 8 6 P5 R
def e5 : Int := (S22.quick 384 6 8 bias 6 (rvec 292 R))
theorem eq5 : e5 = y5 := by decide +kernel
theorem ok5 : Run 384 8 bias 292 R 6 P5 y5 :=
  (Run.quickSource 384 8 bias 292 R 6 S22).finish eq5
def y6 : Int := seedEval% 384 8 5 P6 R
def e6 : Int := (S24.quick 384 6 8 bias 5 (rvec 292 R))
theorem eq6 : e6 = y6 := by decide +kernel
theorem ok6 : Run 384 8 bias 292 R 5 P6 y6 :=
  (Run.quickSource 384 8 bias 292 R 5 S24).finish eq6
def y7 : Int := seedNext% 384 8 6 P7 R [P6] [y6]
def e7 : Int := (Int.add (S26.quick 384 6 8 bias 6 (rvec 292 R)) (Int.add (S27.quick 384 6 8 bias 6 (rvec 292 R)) (Int.add (S28.quick 384 6 8 bias 6 (rvec 292 R)) (shortcut 384 8 bias 5 5 y6))))
theorem eq7 : e7 = y7 := by decide +kernel
theorem ok7 : Run 384 8 bias 292 R 6 P7 y7 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 6 S26) (Run.add (Run.quickSource 384 8 bias 292 R 6 S27) (Run.add (Run.quickSource 384 8 bias 292 R 6 S28) (Run.quickUp 5 ok6)))).finish eq7
def y8 : Int := seedEval% 384 8 5 P8 R
def e8 : Int := (S30.quick 384 6 8 bias 5 (rvec 292 R))
theorem eq8 : e8 = y8 := by decide +kernel
theorem ok8 : Run 384 8 bias 292 R 5 P8 y8 :=
  (Run.quickSource 384 8 bias 292 R 5 S30).finish eq8
def y9 : Int := seedEval% 384 8 5 P9 R
def e9 : Int := (S32.quick 384 6 8 bias 5 (rvec 292 R))
theorem eq9 : e9 = y9 := by decide +kernel
theorem ok9 : Run 384 8 bias 292 R 5 P9 y9 :=
  (Run.quickSource 384 8 bias 292 R 5 S32).finish eq9
def y10 : Int := seedEval% 384 8 3 P10 R
def e10 : Int := (S34.quick 384 6 8 bias 3 (rvec 292 R))
theorem eq10 : e10 = y10 := by decide +kernel
theorem ok10 : Run 384 8 bias 292 R 3 P10 y10 :=
  (Run.quickSource 384 8 bias 292 R 3 S34).finish eq10
def y11 : Int := seedEval% 384 8 2 P11 R
def e11 : Int := (S36.quick 384 6 8 bias 2 (rvec 292 R))
theorem eq11 : e11 = y11 := by decide +kernel
theorem ok11 : Run 384 8 bias 292 R 2 P11 y11 :=
  (Run.quickSource 384 8 bias 292 R 2 S36).finish eq11
def y12 : Int := seedEval% 384 8 3 P12 R
def e12 : Int := (S38.quick 384 6 8 bias 3 (rvec 292 R))
theorem eq12 : e12 = y12 := by decide +kernel
theorem ok12 : Run 384 8 bias 292 R 3 P12 y12 :=
  (Run.quickSource 384 8 bias 292 R 3 S38).finish eq12
def y13 : Int := seedNext% 384 8 4 P13 R [P11,P12] [y11,y12]
def e13 : Int := (Int.add (S40.quick 384 6 8 bias 4 (rvec 292 R)) (Int.add (S41.quick 384 6 8 bias 4 (rvec 292 R)) (Int.add (shortcut 384 8 bias 5 3 (Int.add (S42.quick 384 6 8 bias 3 (rvec 292 R)) (Int.add (S43.quick 384 6 8 bias 3 (rvec 292 R)) (Int.add (S44.quick 384 6 8 bias 3 (rvec 292 R)) (shortcut 384 8 bias 5 2 y11))))) (shortcut 384 8 bias 6 3 y12))))
theorem eq13 : e13 = y13 := by decide +kernel
theorem ok13 : Run 384 8 bias 292 R 4 P13 y13 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 4 S40) (Run.add (Run.quickSource 384 8 bias 292 R 4 S41) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 292 R 3 S42) (Run.add (Run.quickSource 384 8 bias 292 R 3 S43) (Run.add (Run.quickSource 384 8 bias 292 R 3 S44) (Run.quickUp 5 ok11))))) (Run.quickUp 6 ok12)))).finish eq13
def y14 : Int := seedNext% 384 8 5 P14 R [P10,P13] [y10,y13]
def e14 : Int := (Int.add (S46.quick 384 6 8 bias 5 (rvec 292 R)) (Int.add (shortcut 384 8 bias 5 4 (Int.add (S47.quick 384 6 8 bias 4 (rvec 292 R)) (Int.add (S48.quick 384 6 8 bias 4 (rvec 292 R)) (Int.add (S49.quick 384 6 8 bias 4 (rvec 292 R)) (shortcut 384 8 bias 5 3 y10))))) (shortcut 384 8 bias 6 4 y13)))
theorem eq14 : e14 = y14 := by decide +kernel
theorem ok14 : Run 384 8 bias 292 R 5 P14 y14 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 5 S46) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 292 R 4 S47) (Run.add (Run.quickSource 384 8 bias 292 R 4 S48) (Run.add (Run.quickSource 384 8 bias 292 R 4 S49) (Run.quickUp 5 ok10))))) (Run.quickUp 6 ok13))).finish eq14
def y15 : Int := seedNext% 384 8 6 P15 R [P8,P9,P14] [y8,y9,y14]
def e15 : Int := (Int.add (Int.add (S51.quick 384 6 8 bias 6 (rvec 292 R)) (shortcut 384 8 bias 4 5 y8)) (Int.add (shortcut 384 8 bias 5 5 (Int.add (S52.quick 384 6 8 bias 5 (rvec 292 R)) (Int.add (S53.quick 384 6 8 bias 5 (rvec 292 R)) y9))) (shortcut 384 8 bias 6 5 (Int.add (S54.quick 384 6 8 bias 5 (rvec 292 R)) y14))))
theorem eq15 : e15 = y15 := by decide +kernel
theorem ok15 : Run 384 8 bias 292 R 6 P15 y15 :=
  (Run.add (Run.add (Run.quickSource 384 8 bias 292 R 6 S51) (Run.quickUp 4 ok8)) (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 292 R 5 S52) (Run.add (Run.quickSource 384 8 bias 292 R 5 S53) ok9))) (Run.quickUp 6 (Run.add (Run.quickSource 384 8 bias 292 R 5 S54) ok14)))).finish eq15
def y16 : Int := seedNext% 384 8 7 P16 R [P5,P7,P15] [y5,y7,y15]
def e16 : Int := (Int.add (S56.quick 384 6 8 bias 7 (rvec 292 R)) (Int.add (Int.add (S57.quick 384 6 8 bias 7 (rvec 292 R)) (shortcut 384 8 bias 4 6 y5)) (Int.add (shortcut 384 8 bias 5 6 y7) (shortcut 384 8 bias 6 6 (Int.add (S58.quick 384 6 8 bias 6 (rvec 292 R)) y15)))))
theorem eq16 : e16 = y16 := by decide +kernel
theorem ok16 : Run 384 8 bias 292 R 7 P16 y16 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 7 S56) (Run.add (Run.add (Run.quickSource 384 8 bias 292 R 7 S57) (Run.quickUp 4 ok5)) (Run.add (Run.quickUp 5 ok7) (Run.quickUp 6 (Run.add (Run.quickSource 384 8 bias 292 R 6 S58) ok15))))).finish eq16
def y17 : Int := seedNext% 384 8 8 P17 R [P4,P16] [y4,y16]
def e17 : Int := (Int.add (shortcut 384 8 bias 5 7 (Int.add (S60.quick 384 6 8 bias 7 (rvec 292 R)) (Int.add (S61.quick 384 6 8 bias 7 (rvec 292 R)) y4))) (shortcut 384 8 bias 6 7 y16))
theorem eq17 : e17 = y17 := by decide +kernel
theorem ok17 : Run 384 8 bias 292 R 8 P17 y17 :=
  (Run.add (Run.quickUp 5 (Run.add (Run.quickSource 384 8 bias 292 R 7 S60) (Run.add (Run.quickSource 384 8 bias 292 R 7 S61) ok4))) (Run.quickUp 6 ok16)).finish eq17
def y18 : Int := seedNext% 384 8 8 P18 R [P1,P17] [y1,y17]
def e18 : Int := (Int.add (S63.quick 384 6 8 bias 8 (rvec 292 R)) (Int.add (Int.add (S64.quick 384 6 8 bias 8 (rvec 292 R)) (shortcut 384 8 bias 4 7 (Int.add (S65.quick 384 6 8 bias 7 (rvec 292 R)) (Int.add (S66.quick 384 6 8 bias 7 (rvec 292 R)) y1)))) y17))
theorem eq18 : e18 = y18 := by decide +kernel
theorem ok18 : Run 384 8 bias 292 R 8 P18 y18 :=
  (Run.add (Run.quickSource 384 8 bias 292 R 8 S63) (Run.add (Run.add (Run.quickSource 384 8 bias 292 R 8 S64) (Run.quickUp 4 (Run.add (Run.quickSource 384 8 bias 292 R 7 S65) (Run.add (Run.quickSource 384 8 bias 292 R 7 S66) ok1)))) ok17)).finish eq18
#print axioms L0
#print axioms ok18
end
end D4.Seed.PayMassOne21C21
