import SpinBatch0
import SpinBatch1
import SpinBatch2
import SpinBatch3
import SpinCover

/-! Degree fourteen spin table contract. The explicit column list is
kernel-checked against every required index, including the endpoints.
The proposed coefficients are used only via the checked row identities. -/
noncomputable section
namespace D4.Spin.Sparse
open Digits Digits.Batches
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

private def accepted : List Digits.Key := [
  (0,0,0), (0,1,0), (0,2,0), (0,2,2), (0,3,0), (0,3,2), (0,4,0), (0,4,2),
  (0,4,4), (0,5,0), (0,5,2), (0,5,4), (0,6,0), (0,6,2), (0,6,4), (0,6,6),
  (0,7,0), (0,7,2), (0,7,4), (0,7,6), (0,8,0), (0,8,2), (0,8,4), (0,8,6),
  (0,8,8), (0,9,0), (0,9,2), (0,9,4), (0,9,6), (0,9,8), (0,10,0), (0,10,2),
  (0,10,4), (0,10,6), (0,10,8), (0,10,10), (0,11,0), (0,11,2), (0,11,4), (0,11,6),
  (0,11,8), (0,11,10), (0,12,0), (0,12,2), (0,12,4), (0,12,6), (0,12,8), (0,12,10),
  (0,12,12), (0,13,0), (0,13,2), (0,13,4), (0,13,6), (0,13,8), (0,13,10), (0,13,12),
  (0,14,0), (0,14,2), (0,14,4), (0,14,6), (0,14,8), (0,14,10), (0,14,12), (0,14,14),
  (1,1,1), (1,2,1), (1,3,1), (1,3,3), (1,4,1), (1,4,3), (1,5,1), (1,5,3),
  (1,5,5), (1,6,1), (1,6,3), (1,6,5), (1,7,1), (1,7,3), (1,7,5), (1,7,7),
  (1,8,1), (1,8,3), (1,8,5), (1,8,7), (1,9,1), (1,9,3), (1,9,5), (1,9,7),
  (1,9,9), (1,10,1), (1,10,3), (1,10,5), (1,10,7), (1,10,9), (1,11,1), (1,11,3),
  (1,11,5), (1,11,7), (1,11,9), (1,11,11), (1,12,1), (1,12,3), (1,12,5), (1,12,7),
  (1,12,9), (1,12,11), (2,0,0), (2,1,0), (2,2,0), (2,2,2), (2,3,0), (2,3,2),
  (2,4,0), (2,4,2), (2,4,4), (2,5,0), (2,5,2), (2,5,4), (2,6,0), (2,6,2),
  (2,6,4), (2,6,6), (2,7,0), (2,7,2), (2,7,4), (2,7,6), (2,8,0), (2,8,2),
  (2,8,4), (2,8,6), (2,8,8), (2,9,0), (2,9,2), (2,9,4), (2,9,6), (2,9,8),
  (2,10,0), (2,10,2), (2,10,4), (2,10,6), (2,10,8), (2,10,10), (3,1,1), (3,2,1),
  (3,3,1), (3,3,3), (3,4,1), (3,4,3), (3,5,1), (3,5,3), (3,5,5), (3,6,1),
  (3,6,3), (3,6,5), (3,7,1), (3,7,3), (3,7,5), (3,7,7), (3,8,1), (3,8,3),
  (3,8,5), (3,8,7), (4,0,0), (4,1,0), (4,2,0), (4,2,2), (4,3,0), (4,3,2),
  (4,4,0), (4,4,2), (4,4,4), (4,5,0), (4,5,2), (4,5,4), (4,6,0), (4,6,2),
  (4,6,4), (4,6,6), (5,1,1), (5,2,1), (5,3,1), (5,3,3), (5,4,1), (5,4,3),
  (6,0,0), (6,1,0), (6,2,0), (6,2,2)]

private theorem exhaustive : required 14 = accepted := by decide +kernel

private theorem verified : AllCols table14 accepted :=
  AllCols.cons check0_0_0 <| AllCols.cons check0_1_0 <| AllCols.cons check0_2_0 <|
  AllCols.cons check0_0_2 <| AllCols.cons check0_3_0 <| AllCols.cons check0_1_2 <|
  AllCols.cons check0_4_0 <| AllCols.cons check0_2_2 <| AllCols.cons check0_0_4 <|
  AllCols.cons check0_5_0 <| AllCols.cons check0_3_2 <| AllCols.cons check0_1_4 <|
  AllCols.cons check0_6_0 <| AllCols.cons check0_4_2 <| AllCols.cons check0_2_4 <|
  AllCols.cons check0_0_6 <| AllCols.cons check0_7_0 <| AllCols.cons check0_5_2 <|
  AllCols.cons check0_3_4 <| AllCols.cons check0_1_6 <| AllCols.cons check0_8_0 <|
  AllCols.cons check0_6_2 <| AllCols.cons check0_4_4 <| AllCols.cons check0_2_6 <|
  AllCols.cons check0_0_8 <| AllCols.cons check0_9_0 <| AllCols.cons check0_7_2 <|
  AllCols.cons check0_5_4 <| AllCols.cons check0_3_6 <| AllCols.cons check0_1_8 <|
  AllCols.cons check0_10_0 <| AllCols.cons check0_8_2 <| AllCols.cons check0_6_4 <|
  AllCols.cons check0_4_6 <| AllCols.cons check0_2_8 <| AllCols.cons check0_0_10 <|
  AllCols.cons check0_11_0 <| AllCols.cons check0_9_2 <| AllCols.cons check0_7_4 <|
  AllCols.cons check0_5_6 <| AllCols.cons check0_3_8 <| AllCols.cons check0_1_10 <|
  AllCols.cons check0_12_0 <| AllCols.cons check0_10_2 <| AllCols.cons check0_8_4 <|
  AllCols.cons check0_6_6 <| AllCols.cons check0_4_8 <| AllCols.cons check0_2_10 <|
  AllCols.cons check0_0_12 <| AllCols.cons check0_13_0 <| AllCols.cons check0_11_2 <|
  AllCols.cons check0_9_4 <| AllCols.cons check0_7_6 <| AllCols.cons check0_5_8 <|
  AllCols.cons check0_3_10 <| AllCols.cons check0_1_12 <| AllCols.cons check0_14_0 <|
  AllCols.cons check0_12_2 <| AllCols.cons check0_10_4 <| AllCols.cons check0_8_6 <|
  AllCols.cons check0_6_8 <| AllCols.cons check0_4_10 <| AllCols.cons check0_2_12 <|
  AllCols.cons check0_0_14 <| AllCols.cons check1_0_1 <| AllCols.cons check1_1_1 <|
  AllCols.cons check1_2_1 <| AllCols.cons check1_0_3 <| AllCols.cons check1_3_1 <|
  AllCols.cons check1_1_3 <| AllCols.cons check1_4_1 <| AllCols.cons check1_2_3 <|
  AllCols.cons check1_0_5 <| AllCols.cons check1_5_1 <| AllCols.cons check1_3_3 <|
  AllCols.cons check1_1_5 <| AllCols.cons check1_6_1 <| AllCols.cons check1_4_3 <|
  AllCols.cons check1_2_5 <| AllCols.cons check1_0_7 <| AllCols.cons check1_7_1 <|
  AllCols.cons check1_5_3 <| AllCols.cons check1_3_5 <| AllCols.cons check1_1_7 <|
  AllCols.cons check1_8_1 <| AllCols.cons check1_6_3 <| AllCols.cons check1_4_5 <|
  AllCols.cons check1_2_7 <| AllCols.cons check1_0_9 <| AllCols.cons check1_9_1 <|
  AllCols.cons check1_7_3 <| AllCols.cons check1_5_5 <| AllCols.cons check1_3_7 <|
  AllCols.cons check1_1_9 <| AllCols.cons check1_10_1 <| AllCols.cons check1_8_3 <|
  AllCols.cons check1_6_5 <| AllCols.cons check1_4_7 <| AllCols.cons check1_2_9 <|
  AllCols.cons check1_0_11 <| AllCols.cons check1_11_1 <| AllCols.cons check1_9_3 <|
  AllCols.cons check1_7_5 <| AllCols.cons check1_5_7 <| AllCols.cons check1_3_9 <|
  AllCols.cons check1_1_11 <| AllCols.cons check2_0_0 <| AllCols.cons check2_1_0 <|
  AllCols.cons check2_2_0 <| AllCols.cons check2_0_2 <| AllCols.cons check2_3_0 <|
  AllCols.cons check2_1_2 <| AllCols.cons check2_4_0 <| AllCols.cons check2_2_2 <|
  AllCols.cons check2_0_4 <| AllCols.cons check2_5_0 <| AllCols.cons check2_3_2 <|
  AllCols.cons check2_1_4 <| AllCols.cons check2_6_0 <| AllCols.cons check2_4_2 <|
  AllCols.cons check2_2_4 <| AllCols.cons check2_0_6 <| AllCols.cons check2_7_0 <|
  AllCols.cons check2_5_2 <| AllCols.cons check2_3_4 <| AllCols.cons check2_1_6 <|
  AllCols.cons check2_8_0 <| AllCols.cons check2_6_2 <| AllCols.cons check2_4_4 <|
  AllCols.cons check2_2_6 <| AllCols.cons check2_0_8 <| AllCols.cons check2_9_0 <|
  AllCols.cons check2_7_2 <| AllCols.cons check2_5_4 <| AllCols.cons check2_3_6 <|
  AllCols.cons check2_1_8 <| AllCols.cons check2_10_0 <| AllCols.cons check2_8_2 <|
  AllCols.cons check2_6_4 <| AllCols.cons check2_4_6 <| AllCols.cons check2_2_8 <|
  AllCols.cons check2_0_10 <| AllCols.cons check3_0_1 <| AllCols.cons check3_1_1 <|
  AllCols.cons check3_2_1 <| AllCols.cons check3_0_3 <| AllCols.cons check3_3_1 <|
  AllCols.cons check3_1_3 <| AllCols.cons check3_4_1 <| AllCols.cons check3_2_3 <|
  AllCols.cons check3_0_5 <| AllCols.cons check3_5_1 <| AllCols.cons check3_3_3 <|
  AllCols.cons check3_1_5 <| AllCols.cons check3_6_1 <| AllCols.cons check3_4_3 <|
  AllCols.cons check3_2_5 <| AllCols.cons check3_0_7 <| AllCols.cons check3_7_1 <|
  AllCols.cons check3_5_3 <| AllCols.cons check3_3_5 <| AllCols.cons check3_1_7 <|
  AllCols.cons check4_0_0 <| AllCols.cons check4_1_0 <| AllCols.cons check4_2_0 <|
  AllCols.cons check4_0_2 <| AllCols.cons check4_3_0 <| AllCols.cons check4_1_2 <|
  AllCols.cons check4_4_0 <| AllCols.cons check4_2_2 <| AllCols.cons check4_0_4 <|
  AllCols.cons check4_5_0 <| AllCols.cons check4_3_2 <| AllCols.cons check4_1_4 <|
  AllCols.cons check4_6_0 <| AllCols.cons check4_4_2 <| AllCols.cons check4_2_4 <|
  AllCols.cons check4_0_6 <| AllCols.cons check5_0_1 <| AllCols.cons check5_1_1 <|
  AllCols.cons check5_2_1 <| AllCols.cons check5_0_3 <| AllCols.cons check5_3_1 <|
  AllCols.cons check5_1_3 <| AllCols.cons check6_0_0 <| AllCols.cons check6_1_0 <|
  AllCols.cons check6_2_0 <| AllCols.cons check6_0_2 <|
  AllCols.empty table14

theorem pass14 : Table.Pass table14 14 := verified.pass exhaustive

#print axioms exhaustive
#print axioms pass14
end D4.Spin.Sparse
