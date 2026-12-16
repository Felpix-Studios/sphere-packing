import SpinColumnProof
import SpinNodes
import SpinData

namespace D4.Spin.Digits.Batches
open Sparse Nodes
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private def rad0_0_0 : Rad := ⟨0,0,240⟩
private theorem tested0_0_0 :
    column rad0_0_0 denom14 0 0 0 Digits.unit raw14 = true := by decide +kernel
theorem check0_0_0 : ColOK table14 0 0 0 :=
  column_ok (s:=0) (j:=0) (p:=rad0_0_0) rfl rfl (start rad0_0_0) (by decide) tested0_0_0

private def rad0_1_0 : Rad := ⟨1,0,240⟩
private theorem tested0_1_0 :
    column rad0_1_0 denom14 1 0 0 (n0_1_0 rad0_1_0) raw14 = true := by decide +kernel
theorem check0_1_0 : ColOK table14 0 1 0 :=
  column_ok (s:=1) (j:=0) (p:=rad0_1_0) rfl rfl (n0_1_0_ok rad0_1_0) (by decide) tested0_1_0

private def rad0_2_0 : Rad := ⟨2,0,240⟩
private theorem tested0_2_0 :
    column rad0_2_0 denom14 2 0 0 (n0_2_0 rad0_2_0) raw14 = true := by decide +kernel
theorem check0_2_0 : ColOK table14 0 2 0 :=
  column_ok (s:=2) (j:=0) (p:=rad0_2_0) rfl rfl (n0_2_0_ok rad0_2_0) (by decide) tested0_2_0

private def rad0_0_2 : Rad := ⟨0,2,240⟩
private theorem tested0_0_2 :
    column rad0_0_2 denom14 2 0 2 (n0_0_2 rad0_0_2) raw14 = true := by decide +kernel
theorem check0_0_2 : ColOK table14 0 2 2 :=
  column_ok (s:=2) (j:=2) (p:=rad0_0_2) rfl rfl (n0_0_2_ok rad0_0_2) (by decide) tested0_0_2

private def rad0_3_0 : Rad := ⟨3,0,240⟩
private theorem tested0_3_0 :
    column rad0_3_0 denom14 3 0 0 (n0_3_0 rad0_3_0) raw14 = true := by decide +kernel
theorem check0_3_0 : ColOK table14 0 3 0 :=
  column_ok (s:=3) (j:=0) (p:=rad0_3_0) rfl rfl (n0_3_0_ok rad0_3_0) (by decide) tested0_3_0

private def rad0_1_2 : Rad := ⟨1,2,240⟩
private theorem tested0_1_2 :
    column rad0_1_2 denom14 3 0 2 (n0_1_2 rad0_1_2) raw14 = true := by decide +kernel
theorem check0_1_2 : ColOK table14 0 3 2 :=
  column_ok (s:=3) (j:=2) (p:=rad0_1_2) rfl rfl (n0_1_2_ok rad0_1_2) (by decide) tested0_1_2

private def rad0_4_0 : Rad := ⟨4,0,240⟩
private theorem tested0_4_0 :
    column rad0_4_0 denom14 4 0 0 (n0_4_0 rad0_4_0) raw14 = true := by decide +kernel
theorem check0_4_0 : ColOK table14 0 4 0 :=
  column_ok (s:=4) (j:=0) (p:=rad0_4_0) rfl rfl (n0_4_0_ok rad0_4_0) (by decide) tested0_4_0

private def rad0_2_2 : Rad := ⟨2,2,240⟩
private theorem tested0_2_2 :
    column rad0_2_2 denom14 4 0 2 (n0_2_2 rad0_2_2) raw14 = true := by decide +kernel
theorem check0_2_2 : ColOK table14 0 4 2 :=
  column_ok (s:=4) (j:=2) (p:=rad0_2_2) rfl rfl (n0_2_2_ok rad0_2_2) (by decide) tested0_2_2

private def rad0_0_4 : Rad := ⟨0,4,240⟩
private theorem tested0_0_4 :
    column rad0_0_4 denom14 4 0 4 (n0_0_4 rad0_0_4) raw14 = true := by decide +kernel
theorem check0_0_4 : ColOK table14 0 4 4 :=
  column_ok (s:=4) (j:=4) (p:=rad0_0_4) rfl rfl (n0_0_4_ok rad0_0_4) (by decide) tested0_0_4

private def rad0_5_0 : Rad := ⟨5,0,240⟩
private theorem tested0_5_0 :
    column rad0_5_0 denom14 5 0 0 (n0_5_0 rad0_5_0) raw14 = true := by decide +kernel
theorem check0_5_0 : ColOK table14 0 5 0 :=
  column_ok (s:=5) (j:=0) (p:=rad0_5_0) rfl rfl (n0_5_0_ok rad0_5_0) (by decide) tested0_5_0

private def rad0_3_2 : Rad := ⟨3,2,240⟩
private theorem tested0_3_2 :
    column rad0_3_2 denom14 5 0 2 (n0_3_2 rad0_3_2) raw14 = true := by decide +kernel
theorem check0_3_2 : ColOK table14 0 5 2 :=
  column_ok (s:=5) (j:=2) (p:=rad0_3_2) rfl rfl (n0_3_2_ok rad0_3_2) (by decide) tested0_3_2

private def rad0_1_4 : Rad := ⟨1,4,240⟩
private theorem tested0_1_4 :
    column rad0_1_4 denom14 5 0 4 (n0_1_4 rad0_1_4) raw14 = true := by decide +kernel
theorem check0_1_4 : ColOK table14 0 5 4 :=
  column_ok (s:=5) (j:=4) (p:=rad0_1_4) rfl rfl (n0_1_4_ok rad0_1_4) (by decide) tested0_1_4

private def rad0_6_0 : Rad := ⟨6,0,240⟩
private theorem tested0_6_0 :
    column rad0_6_0 denom14 6 0 0 (n0_6_0 rad0_6_0) raw14 = true := by decide +kernel
theorem check0_6_0 : ColOK table14 0 6 0 :=
  column_ok (s:=6) (j:=0) (p:=rad0_6_0) rfl rfl (n0_6_0_ok rad0_6_0) (by decide) tested0_6_0

private def rad0_4_2 : Rad := ⟨4,2,240⟩
private theorem tested0_4_2 :
    column rad0_4_2 denom14 6 0 2 (n0_4_2 rad0_4_2) raw14 = true := by decide +kernel
theorem check0_4_2 : ColOK table14 0 6 2 :=
  column_ok (s:=6) (j:=2) (p:=rad0_4_2) rfl rfl (n0_4_2_ok rad0_4_2) (by decide) tested0_4_2

private def rad0_2_4 : Rad := ⟨2,4,240⟩
private theorem tested0_2_4 :
    column rad0_2_4 denom14 6 0 4 (n0_2_4 rad0_2_4) raw14 = true := by decide +kernel
theorem check0_2_4 : ColOK table14 0 6 4 :=
  column_ok (s:=6) (j:=4) (p:=rad0_2_4) rfl rfl (n0_2_4_ok rad0_2_4) (by decide) tested0_2_4

private def rad0_0_6 : Rad := ⟨0,6,240⟩
private theorem tested0_0_6 :
    column rad0_0_6 denom14 6 0 6 (n0_0_6 rad0_0_6) raw14 = true := by decide +kernel
theorem check0_0_6 : ColOK table14 0 6 6 :=
  column_ok (s:=6) (j:=6) (p:=rad0_0_6) rfl rfl (n0_0_6_ok rad0_0_6) (by decide) tested0_0_6

private def rad0_7_0 : Rad := ⟨7,0,240⟩
private theorem tested0_7_0 :
    column rad0_7_0 denom14 7 0 0 (n0_7_0 rad0_7_0) raw14 = true := by decide +kernel
theorem check0_7_0 : ColOK table14 0 7 0 :=
  column_ok (s:=7) (j:=0) (p:=rad0_7_0) rfl rfl (n0_7_0_ok rad0_7_0) (by decide) tested0_7_0

private def rad0_5_2 : Rad := ⟨5,2,240⟩
private theorem tested0_5_2 :
    column rad0_5_2 denom14 7 0 2 (n0_5_2 rad0_5_2) raw14 = true := by decide +kernel
theorem check0_5_2 : ColOK table14 0 7 2 :=
  column_ok (s:=7) (j:=2) (p:=rad0_5_2) rfl rfl (n0_5_2_ok rad0_5_2) (by decide) tested0_5_2

private def rad0_3_4 : Rad := ⟨3,4,240⟩
private theorem tested0_3_4 :
    column rad0_3_4 denom14 7 0 4 (n0_3_4 rad0_3_4) raw14 = true := by decide +kernel
theorem check0_3_4 : ColOK table14 0 7 4 :=
  column_ok (s:=7) (j:=4) (p:=rad0_3_4) rfl rfl (n0_3_4_ok rad0_3_4) (by decide) tested0_3_4

private def rad0_1_6 : Rad := ⟨1,6,240⟩
private theorem tested0_1_6 :
    column rad0_1_6 denom14 7 0 6 (n0_1_6 rad0_1_6) raw14 = true := by decide +kernel
theorem check0_1_6 : ColOK table14 0 7 6 :=
  column_ok (s:=7) (j:=6) (p:=rad0_1_6) rfl rfl (n0_1_6_ok rad0_1_6) (by decide) tested0_1_6

private def rad0_8_0 : Rad := ⟨8,0,240⟩
private theorem tested0_8_0 :
    column rad0_8_0 denom14 8 0 0 (n0_8_0 rad0_8_0) raw14 = true := by decide +kernel
theorem check0_8_0 : ColOK table14 0 8 0 :=
  column_ok (s:=8) (j:=0) (p:=rad0_8_0) rfl rfl (n0_8_0_ok rad0_8_0) (by decide) tested0_8_0

private def rad0_6_2 : Rad := ⟨6,2,240⟩
private theorem tested0_6_2 :
    column rad0_6_2 denom14 8 0 2 (n0_6_2 rad0_6_2) raw14 = true := by decide +kernel
theorem check0_6_2 : ColOK table14 0 8 2 :=
  column_ok (s:=8) (j:=2) (p:=rad0_6_2) rfl rfl (n0_6_2_ok rad0_6_2) (by decide) tested0_6_2

private def rad0_4_4 : Rad := ⟨4,4,240⟩
private theorem tested0_4_4 :
    column rad0_4_4 denom14 8 0 4 (n0_4_4 rad0_4_4) raw14 = true := by decide +kernel
theorem check0_4_4 : ColOK table14 0 8 4 :=
  column_ok (s:=8) (j:=4) (p:=rad0_4_4) rfl rfl (n0_4_4_ok rad0_4_4) (by decide) tested0_4_4

private def rad0_2_6 : Rad := ⟨2,6,240⟩
private theorem tested0_2_6 :
    column rad0_2_6 denom14 8 0 6 (n0_2_6 rad0_2_6) raw14 = true := by decide +kernel
theorem check0_2_6 : ColOK table14 0 8 6 :=
  column_ok (s:=8) (j:=6) (p:=rad0_2_6) rfl rfl (n0_2_6_ok rad0_2_6) (by decide) tested0_2_6

private def rad0_0_8 : Rad := ⟨0,8,240⟩
private theorem tested0_0_8 :
    column rad0_0_8 denom14 8 0 8 (n0_0_8 rad0_0_8) raw14 = true := by decide +kernel
theorem check0_0_8 : ColOK table14 0 8 8 :=
  column_ok (s:=8) (j:=8) (p:=rad0_0_8) rfl rfl (n0_0_8_ok rad0_0_8) (by decide) tested0_0_8

private def rad0_9_0 : Rad := ⟨9,0,240⟩
private theorem tested0_9_0 :
    column rad0_9_0 denom14 9 0 0 (n0_9_0 rad0_9_0) raw14 = true := by decide +kernel
theorem check0_9_0 : ColOK table14 0 9 0 :=
  column_ok (s:=9) (j:=0) (p:=rad0_9_0) rfl rfl (n0_9_0_ok rad0_9_0) (by decide) tested0_9_0

private def rad0_7_2 : Rad := ⟨7,2,240⟩
private theorem tested0_7_2 :
    column rad0_7_2 denom14 9 0 2 (n0_7_2 rad0_7_2) raw14 = true := by decide +kernel
theorem check0_7_2 : ColOK table14 0 9 2 :=
  column_ok (s:=9) (j:=2) (p:=rad0_7_2) rfl rfl (n0_7_2_ok rad0_7_2) (by decide) tested0_7_2

private def rad0_5_4 : Rad := ⟨5,4,240⟩
private theorem tested0_5_4 :
    column rad0_5_4 denom14 9 0 4 (n0_5_4 rad0_5_4) raw14 = true := by decide +kernel
theorem check0_5_4 : ColOK table14 0 9 4 :=
  column_ok (s:=9) (j:=4) (p:=rad0_5_4) rfl rfl (n0_5_4_ok rad0_5_4) (by decide) tested0_5_4

private def rad0_3_6 : Rad := ⟨3,6,240⟩
private theorem tested0_3_6 :
    column rad0_3_6 denom14 9 0 6 (n0_3_6 rad0_3_6) raw14 = true := by decide +kernel
theorem check0_3_6 : ColOK table14 0 9 6 :=
  column_ok (s:=9) (j:=6) (p:=rad0_3_6) rfl rfl (n0_3_6_ok rad0_3_6) (by decide) tested0_3_6

private def rad0_1_8 : Rad := ⟨1,8,240⟩
private theorem tested0_1_8 :
    column rad0_1_8 denom14 9 0 8 (n0_1_8 rad0_1_8) raw14 = true := by decide +kernel
theorem check0_1_8 : ColOK table14 0 9 8 :=
  column_ok (s:=9) (j:=8) (p:=rad0_1_8) rfl rfl (n0_1_8_ok rad0_1_8) (by decide) tested0_1_8

private def rad0_10_0 : Rad := ⟨10,0,240⟩
private theorem tested0_10_0 :
    column rad0_10_0 denom14 10 0 0 (n0_10_0 rad0_10_0) raw14 = true := by decide +kernel
theorem check0_10_0 : ColOK table14 0 10 0 :=
  column_ok (s:=10) (j:=0) (p:=rad0_10_0) rfl rfl (n0_10_0_ok rad0_10_0) (by decide) tested0_10_0

private def rad0_8_2 : Rad := ⟨8,2,240⟩
private theorem tested0_8_2 :
    column rad0_8_2 denom14 10 0 2 (n0_8_2 rad0_8_2) raw14 = true := by decide +kernel
theorem check0_8_2 : ColOK table14 0 10 2 :=
  column_ok (s:=10) (j:=2) (p:=rad0_8_2) rfl rfl (n0_8_2_ok rad0_8_2) (by decide) tested0_8_2

private def rad0_6_4 : Rad := ⟨6,4,240⟩
private theorem tested0_6_4 :
    column rad0_6_4 denom14 10 0 4 (n0_6_4 rad0_6_4) raw14 = true := by decide +kernel
theorem check0_6_4 : ColOK table14 0 10 4 :=
  column_ok (s:=10) (j:=4) (p:=rad0_6_4) rfl rfl (n0_6_4_ok rad0_6_4) (by decide) tested0_6_4

private def rad0_4_6 : Rad := ⟨4,6,240⟩
private theorem tested0_4_6 :
    column rad0_4_6 denom14 10 0 6 (n0_4_6 rad0_4_6) raw14 = true := by decide +kernel
theorem check0_4_6 : ColOK table14 0 10 6 :=
  column_ok (s:=10) (j:=6) (p:=rad0_4_6) rfl rfl (n0_4_6_ok rad0_4_6) (by decide) tested0_4_6

private def rad0_2_8 : Rad := ⟨2,8,240⟩
private theorem tested0_2_8 :
    column rad0_2_8 denom14 10 0 8 (n0_2_8 rad0_2_8) raw14 = true := by decide +kernel
theorem check0_2_8 : ColOK table14 0 10 8 :=
  column_ok (s:=10) (j:=8) (p:=rad0_2_8) rfl rfl (n0_2_8_ok rad0_2_8) (by decide) tested0_2_8

private def rad0_0_10 : Rad := ⟨0,10,240⟩
private theorem tested0_0_10 :
    column rad0_0_10 denom14 10 0 10 (n0_0_10 rad0_0_10) raw14 = true := by decide +kernel
theorem check0_0_10 : ColOK table14 0 10 10 :=
  column_ok (s:=10) (j:=10) (p:=rad0_0_10) rfl rfl (n0_0_10_ok rad0_0_10) (by decide) tested0_0_10

private def rad0_11_0 : Rad := ⟨11,0,240⟩
private theorem tested0_11_0 :
    column rad0_11_0 denom14 11 0 0 (n0_11_0 rad0_11_0) raw14 = true := by decide +kernel
theorem check0_11_0 : ColOK table14 0 11 0 :=
  column_ok (s:=11) (j:=0) (p:=rad0_11_0) rfl rfl (n0_11_0_ok rad0_11_0) (by decide) tested0_11_0

private def rad0_9_2 : Rad := ⟨9,2,240⟩
private theorem tested0_9_2 :
    column rad0_9_2 denom14 11 0 2 (n0_9_2 rad0_9_2) raw14 = true := by decide +kernel
theorem check0_9_2 : ColOK table14 0 11 2 :=
  column_ok (s:=11) (j:=2) (p:=rad0_9_2) rfl rfl (n0_9_2_ok rad0_9_2) (by decide) tested0_9_2

private def rad0_7_4 : Rad := ⟨7,4,240⟩
private theorem tested0_7_4 :
    column rad0_7_4 denom14 11 0 4 (n0_7_4 rad0_7_4) raw14 = true := by decide +kernel
theorem check0_7_4 : ColOK table14 0 11 4 :=
  column_ok (s:=11) (j:=4) (p:=rad0_7_4) rfl rfl (n0_7_4_ok rad0_7_4) (by decide) tested0_7_4

private def rad0_5_6 : Rad := ⟨5,6,240⟩
private theorem tested0_5_6 :
    column rad0_5_6 denom14 11 0 6 (n0_5_6 rad0_5_6) raw14 = true := by decide +kernel
theorem check0_5_6 : ColOK table14 0 11 6 :=
  column_ok (s:=11) (j:=6) (p:=rad0_5_6) rfl rfl (n0_5_6_ok rad0_5_6) (by decide) tested0_5_6

private def rad0_3_8 : Rad := ⟨3,8,240⟩
private theorem tested0_3_8 :
    column rad0_3_8 denom14 11 0 8 (n0_3_8 rad0_3_8) raw14 = true := by decide +kernel
theorem check0_3_8 : ColOK table14 0 11 8 :=
  column_ok (s:=11) (j:=8) (p:=rad0_3_8) rfl rfl (n0_3_8_ok rad0_3_8) (by decide) tested0_3_8

private def rad0_1_10 : Rad := ⟨1,10,240⟩
private theorem tested0_1_10 :
    column rad0_1_10 denom14 11 0 10 (n0_1_10 rad0_1_10) raw14 = true := by decide +kernel
theorem check0_1_10 : ColOK table14 0 11 10 :=
  column_ok (s:=11) (j:=10) (p:=rad0_1_10) rfl rfl (n0_1_10_ok rad0_1_10) (by decide) tested0_1_10

private def rad0_12_0 : Rad := ⟨12,0,240⟩
private theorem tested0_12_0 :
    column rad0_12_0 denom14 12 0 0 (n0_12_0 rad0_12_0) raw14 = true := by decide +kernel
theorem check0_12_0 : ColOK table14 0 12 0 :=
  column_ok (s:=12) (j:=0) (p:=rad0_12_0) rfl rfl (n0_12_0_ok rad0_12_0) (by decide) tested0_12_0

private def rad0_10_2 : Rad := ⟨10,2,240⟩
private theorem tested0_10_2 :
    column rad0_10_2 denom14 12 0 2 (n0_10_2 rad0_10_2) raw14 = true := by decide +kernel
theorem check0_10_2 : ColOK table14 0 12 2 :=
  column_ok (s:=12) (j:=2) (p:=rad0_10_2) rfl rfl (n0_10_2_ok rad0_10_2) (by decide) tested0_10_2

private def rad0_8_4 : Rad := ⟨8,4,240⟩
private theorem tested0_8_4 :
    column rad0_8_4 denom14 12 0 4 (n0_8_4 rad0_8_4) raw14 = true := by decide +kernel
theorem check0_8_4 : ColOK table14 0 12 4 :=
  column_ok (s:=12) (j:=4) (p:=rad0_8_4) rfl rfl (n0_8_4_ok rad0_8_4) (by decide) tested0_8_4

private def rad0_6_6 : Rad := ⟨6,6,240⟩
private theorem tested0_6_6 :
    column rad0_6_6 denom14 12 0 6 (n0_6_6 rad0_6_6) raw14 = true := by decide +kernel
theorem check0_6_6 : ColOK table14 0 12 6 :=
  column_ok (s:=12) (j:=6) (p:=rad0_6_6) rfl rfl (n0_6_6_ok rad0_6_6) (by decide) tested0_6_6

private def rad0_4_8 : Rad := ⟨4,8,240⟩
private theorem tested0_4_8 :
    column rad0_4_8 denom14 12 0 8 (n0_4_8 rad0_4_8) raw14 = true := by decide +kernel
theorem check0_4_8 : ColOK table14 0 12 8 :=
  column_ok (s:=12) (j:=8) (p:=rad0_4_8) rfl rfl (n0_4_8_ok rad0_4_8) (by decide) tested0_4_8

private def rad0_2_10 : Rad := ⟨2,10,240⟩
private theorem tested0_2_10 :
    column rad0_2_10 denom14 12 0 10 (n0_2_10 rad0_2_10) raw14 = true := by decide +kernel
theorem check0_2_10 : ColOK table14 0 12 10 :=
  column_ok (s:=12) (j:=10) (p:=rad0_2_10) rfl rfl (n0_2_10_ok rad0_2_10) (by decide) tested0_2_10

private def rad0_0_12 : Rad := ⟨0,12,240⟩
private theorem tested0_0_12 :
    column rad0_0_12 denom14 12 0 12 (n0_0_12 rad0_0_12) raw14 = true := by decide +kernel
theorem check0_0_12 : ColOK table14 0 12 12 :=
  column_ok (s:=12) (j:=12) (p:=rad0_0_12) rfl rfl (n0_0_12_ok rad0_0_12) (by decide) tested0_0_12

private def rad0_13_0 : Rad := ⟨13,0,240⟩
private theorem tested0_13_0 :
    column rad0_13_0 denom14 13 0 0 (n0_13_0 rad0_13_0) raw14 = true := by decide +kernel
theorem check0_13_0 : ColOK table14 0 13 0 :=
  column_ok (s:=13) (j:=0) (p:=rad0_13_0) rfl rfl (n0_13_0_ok rad0_13_0) (by decide) tested0_13_0

private def rad0_11_2 : Rad := ⟨11,2,240⟩
private theorem tested0_11_2 :
    column rad0_11_2 denom14 13 0 2 (n0_11_2 rad0_11_2) raw14 = true := by decide +kernel
theorem check0_11_2 : ColOK table14 0 13 2 :=
  column_ok (s:=13) (j:=2) (p:=rad0_11_2) rfl rfl (n0_11_2_ok rad0_11_2) (by decide) tested0_11_2

private def rad0_9_4 : Rad := ⟨9,4,240⟩
private theorem tested0_9_4 :
    column rad0_9_4 denom14 13 0 4 (n0_9_4 rad0_9_4) raw14 = true := by decide +kernel
theorem check0_9_4 : ColOK table14 0 13 4 :=
  column_ok (s:=13) (j:=4) (p:=rad0_9_4) rfl rfl (n0_9_4_ok rad0_9_4) (by decide) tested0_9_4

private def rad0_7_6 : Rad := ⟨7,6,240⟩
private theorem tested0_7_6 :
    column rad0_7_6 denom14 13 0 6 (n0_7_6 rad0_7_6) raw14 = true := by decide +kernel
theorem check0_7_6 : ColOK table14 0 13 6 :=
  column_ok (s:=13) (j:=6) (p:=rad0_7_6) rfl rfl (n0_7_6_ok rad0_7_6) (by decide) tested0_7_6

private def rad0_5_8 : Rad := ⟨5,8,240⟩
private theorem tested0_5_8 :
    column rad0_5_8 denom14 13 0 8 (n0_5_8 rad0_5_8) raw14 = true := by decide +kernel
theorem check0_5_8 : ColOK table14 0 13 8 :=
  column_ok (s:=13) (j:=8) (p:=rad0_5_8) rfl rfl (n0_5_8_ok rad0_5_8) (by decide) tested0_5_8

private def rad0_3_10 : Rad := ⟨3,10,240⟩
private theorem tested0_3_10 :
    column rad0_3_10 denom14 13 0 10 (n0_3_10 rad0_3_10) raw14 = true := by decide +kernel
theorem check0_3_10 : ColOK table14 0 13 10 :=
  column_ok (s:=13) (j:=10) (p:=rad0_3_10) rfl rfl (n0_3_10_ok rad0_3_10) (by decide) tested0_3_10

private def rad0_1_12 : Rad := ⟨1,12,240⟩
private theorem tested0_1_12 :
    column rad0_1_12 denom14 13 0 12 (n0_1_12 rad0_1_12) raw14 = true := by decide +kernel
theorem check0_1_12 : ColOK table14 0 13 12 :=
  column_ok (s:=13) (j:=12) (p:=rad0_1_12) rfl rfl (n0_1_12_ok rad0_1_12) (by decide) tested0_1_12

private def rad0_14_0 : Rad := ⟨14,0,240⟩
private theorem tested0_14_0 :
    column rad0_14_0 denom14 14 0 0 (n0_14_0 rad0_14_0) raw14 = true := by decide +kernel
theorem check0_14_0 : ColOK table14 0 14 0 :=
  column_ok (s:=14) (j:=0) (p:=rad0_14_0) rfl rfl (n0_14_0_ok rad0_14_0) (by decide) tested0_14_0

private def rad0_12_2 : Rad := ⟨12,2,240⟩
private theorem tested0_12_2 :
    column rad0_12_2 denom14 14 0 2 (n0_12_2 rad0_12_2) raw14 = true := by decide +kernel
theorem check0_12_2 : ColOK table14 0 14 2 :=
  column_ok (s:=14) (j:=2) (p:=rad0_12_2) rfl rfl (n0_12_2_ok rad0_12_2) (by decide) tested0_12_2

private def rad0_10_4 : Rad := ⟨10,4,240⟩
private theorem tested0_10_4 :
    column rad0_10_4 denom14 14 0 4 (n0_10_4 rad0_10_4) raw14 = true := by decide +kernel
theorem check0_10_4 : ColOK table14 0 14 4 :=
  column_ok (s:=14) (j:=4) (p:=rad0_10_4) rfl rfl (n0_10_4_ok rad0_10_4) (by decide) tested0_10_4

private def rad0_8_6 : Rad := ⟨8,6,240⟩
private theorem tested0_8_6 :
    column rad0_8_6 denom14 14 0 6 (n0_8_6 rad0_8_6) raw14 = true := by decide +kernel
theorem check0_8_6 : ColOK table14 0 14 6 :=
  column_ok (s:=14) (j:=6) (p:=rad0_8_6) rfl rfl (n0_8_6_ok rad0_8_6) (by decide) tested0_8_6

private def rad0_6_8 : Rad := ⟨6,8,240⟩
private theorem tested0_6_8 :
    column rad0_6_8 denom14 14 0 8 (n0_6_8 rad0_6_8) raw14 = true := by decide +kernel
theorem check0_6_8 : ColOK table14 0 14 8 :=
  column_ok (s:=14) (j:=8) (p:=rad0_6_8) rfl rfl (n0_6_8_ok rad0_6_8) (by decide) tested0_6_8

private def rad0_4_10 : Rad := ⟨4,10,240⟩
private theorem tested0_4_10 :
    column rad0_4_10 denom14 14 0 10 (n0_4_10 rad0_4_10) raw14 = true := by decide +kernel
theorem check0_4_10 : ColOK table14 0 14 10 :=
  column_ok (s:=14) (j:=10) (p:=rad0_4_10) rfl rfl (n0_4_10_ok rad0_4_10) (by decide) tested0_4_10

private def rad0_2_12 : Rad := ⟨2,12,240⟩
private theorem tested0_2_12 :
    column rad0_2_12 denom14 14 0 12 (n0_2_12 rad0_2_12) raw14 = true := by decide +kernel
theorem check0_2_12 : ColOK table14 0 14 12 :=
  column_ok (s:=14) (j:=12) (p:=rad0_2_12) rfl rfl (n0_2_12_ok rad0_2_12) (by decide) tested0_2_12

private def rad0_0_14 : Rad := ⟨0,14,240⟩
private theorem tested0_0_14 :
    column rad0_0_14 denom14 14 0 14 (n0_0_14 rad0_0_14) raw14 = true := by decide +kernel
theorem check0_0_14 : ColOK table14 0 14 14 :=
  column_ok (s:=14) (j:=14) (p:=rad0_0_14) rfl rfl (n0_0_14_ok rad0_0_14) (by decide) tested0_0_14

#print axioms check0_0_14
end D4.Spin.Digits.Batches
