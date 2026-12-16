import SpinColumnProof
import SpinNodes
import SpinData

namespace D4.Spin.Digits.Batches
open Sparse Nodes
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private def rad2_0_0 : Rad := ⟨2,2,240⟩
private theorem tested2_0_0 :
    column rad2_0_0 denom14 0 2 0 (n2_0_0 rad2_0_0) raw14 = true := by decide +kernel
theorem check2_0_0 : ColOK table14 2 0 0 :=
  column_ok (s:=0) (j:=0) (p:=rad2_0_0) rfl rfl (n2_0_0_ok rad2_0_0) (by decide) tested2_0_0

private def rad2_1_0 : Rad := ⟨3,2,240⟩
private theorem tested2_1_0 :
    column rad2_1_0 denom14 1 2 0 (n2_1_0 rad2_1_0) raw14 = true := by decide +kernel
theorem check2_1_0 : ColOK table14 2 1 0 :=
  column_ok (s:=1) (j:=0) (p:=rad2_1_0) rfl rfl (n2_1_0_ok rad2_1_0) (by decide) tested2_1_0

private def rad2_2_0 : Rad := ⟨4,2,240⟩
private theorem tested2_2_0 :
    column rad2_2_0 denom14 2 2 0 (n2_2_0 rad2_2_0) raw14 = true := by decide +kernel
theorem check2_2_0 : ColOK table14 2 2 0 :=
  column_ok (s:=2) (j:=0) (p:=rad2_2_0) rfl rfl (n2_2_0_ok rad2_2_0) (by decide) tested2_2_0

private def rad2_0_2 : Rad := ⟨2,4,240⟩
private theorem tested2_0_2 :
    column rad2_0_2 denom14 2 2 2 (n2_0_2 rad2_0_2) raw14 = true := by decide +kernel
theorem check2_0_2 : ColOK table14 2 2 2 :=
  column_ok (s:=2) (j:=2) (p:=rad2_0_2) rfl rfl (n2_0_2_ok rad2_0_2) (by decide) tested2_0_2

private def rad2_3_0 : Rad := ⟨5,2,240⟩
private theorem tested2_3_0 :
    column rad2_3_0 denom14 3 2 0 (n2_3_0 rad2_3_0) raw14 = true := by decide +kernel
theorem check2_3_0 : ColOK table14 2 3 0 :=
  column_ok (s:=3) (j:=0) (p:=rad2_3_0) rfl rfl (n2_3_0_ok rad2_3_0) (by decide) tested2_3_0

private def rad2_1_2 : Rad := ⟨3,4,240⟩
private theorem tested2_1_2 :
    column rad2_1_2 denom14 3 2 2 (n2_1_2 rad2_1_2) raw14 = true := by decide +kernel
theorem check2_1_2 : ColOK table14 2 3 2 :=
  column_ok (s:=3) (j:=2) (p:=rad2_1_2) rfl rfl (n2_1_2_ok rad2_1_2) (by decide) tested2_1_2

private def rad2_4_0 : Rad := ⟨6,2,240⟩
private theorem tested2_4_0 :
    column rad2_4_0 denom14 4 2 0 (n2_4_0 rad2_4_0) raw14 = true := by decide +kernel
theorem check2_4_0 : ColOK table14 2 4 0 :=
  column_ok (s:=4) (j:=0) (p:=rad2_4_0) rfl rfl (n2_4_0_ok rad2_4_0) (by decide) tested2_4_0

private def rad2_2_2 : Rad := ⟨4,4,240⟩
private theorem tested2_2_2 :
    column rad2_2_2 denom14 4 2 2 (n2_2_2 rad2_2_2) raw14 = true := by decide +kernel
theorem check2_2_2 : ColOK table14 2 4 2 :=
  column_ok (s:=4) (j:=2) (p:=rad2_2_2) rfl rfl (n2_2_2_ok rad2_2_2) (by decide) tested2_2_2

private def rad2_0_4 : Rad := ⟨2,6,240⟩
private theorem tested2_0_4 :
    column rad2_0_4 denom14 4 2 4 (n2_0_4 rad2_0_4) raw14 = true := by decide +kernel
theorem check2_0_4 : ColOK table14 2 4 4 :=
  column_ok (s:=4) (j:=4) (p:=rad2_0_4) rfl rfl (n2_0_4_ok rad2_0_4) (by decide) tested2_0_4

private def rad2_5_0 : Rad := ⟨7,2,240⟩
private theorem tested2_5_0 :
    column rad2_5_0 denom14 5 2 0 (n2_5_0 rad2_5_0) raw14 = true := by decide +kernel
theorem check2_5_0 : ColOK table14 2 5 0 :=
  column_ok (s:=5) (j:=0) (p:=rad2_5_0) rfl rfl (n2_5_0_ok rad2_5_0) (by decide) tested2_5_0

private def rad2_3_2 : Rad := ⟨5,4,240⟩
private theorem tested2_3_2 :
    column rad2_3_2 denom14 5 2 2 (n2_3_2 rad2_3_2) raw14 = true := by decide +kernel
theorem check2_3_2 : ColOK table14 2 5 2 :=
  column_ok (s:=5) (j:=2) (p:=rad2_3_2) rfl rfl (n2_3_2_ok rad2_3_2) (by decide) tested2_3_2

private def rad2_1_4 : Rad := ⟨3,6,240⟩
private theorem tested2_1_4 :
    column rad2_1_4 denom14 5 2 4 (n2_1_4 rad2_1_4) raw14 = true := by decide +kernel
theorem check2_1_4 : ColOK table14 2 5 4 :=
  column_ok (s:=5) (j:=4) (p:=rad2_1_4) rfl rfl (n2_1_4_ok rad2_1_4) (by decide) tested2_1_4

private def rad2_6_0 : Rad := ⟨8,2,240⟩
private theorem tested2_6_0 :
    column rad2_6_0 denom14 6 2 0 (n2_6_0 rad2_6_0) raw14 = true := by decide +kernel
theorem check2_6_0 : ColOK table14 2 6 0 :=
  column_ok (s:=6) (j:=0) (p:=rad2_6_0) rfl rfl (n2_6_0_ok rad2_6_0) (by decide) tested2_6_0

private def rad2_4_2 : Rad := ⟨6,4,240⟩
private theorem tested2_4_2 :
    column rad2_4_2 denom14 6 2 2 (n2_4_2 rad2_4_2) raw14 = true := by decide +kernel
theorem check2_4_2 : ColOK table14 2 6 2 :=
  column_ok (s:=6) (j:=2) (p:=rad2_4_2) rfl rfl (n2_4_2_ok rad2_4_2) (by decide) tested2_4_2

private def rad2_2_4 : Rad := ⟨4,6,240⟩
private theorem tested2_2_4 :
    column rad2_2_4 denom14 6 2 4 (n2_2_4 rad2_2_4) raw14 = true := by decide +kernel
theorem check2_2_4 : ColOK table14 2 6 4 :=
  column_ok (s:=6) (j:=4) (p:=rad2_2_4) rfl rfl (n2_2_4_ok rad2_2_4) (by decide) tested2_2_4

private def rad2_0_6 : Rad := ⟨2,8,240⟩
private theorem tested2_0_6 :
    column rad2_0_6 denom14 6 2 6 (n2_0_6 rad2_0_6) raw14 = true := by decide +kernel
theorem check2_0_6 : ColOK table14 2 6 6 :=
  column_ok (s:=6) (j:=6) (p:=rad2_0_6) rfl rfl (n2_0_6_ok rad2_0_6) (by decide) tested2_0_6

private def rad2_7_0 : Rad := ⟨9,2,240⟩
private theorem tested2_7_0 :
    column rad2_7_0 denom14 7 2 0 (n2_7_0 rad2_7_0) raw14 = true := by decide +kernel
theorem check2_7_0 : ColOK table14 2 7 0 :=
  column_ok (s:=7) (j:=0) (p:=rad2_7_0) rfl rfl (n2_7_0_ok rad2_7_0) (by decide) tested2_7_0

private def rad2_5_2 : Rad := ⟨7,4,240⟩
private theorem tested2_5_2 :
    column rad2_5_2 denom14 7 2 2 (n2_5_2 rad2_5_2) raw14 = true := by decide +kernel
theorem check2_5_2 : ColOK table14 2 7 2 :=
  column_ok (s:=7) (j:=2) (p:=rad2_5_2) rfl rfl (n2_5_2_ok rad2_5_2) (by decide) tested2_5_2

private def rad2_3_4 : Rad := ⟨5,6,240⟩
private theorem tested2_3_4 :
    column rad2_3_4 denom14 7 2 4 (n2_3_4 rad2_3_4) raw14 = true := by decide +kernel
theorem check2_3_4 : ColOK table14 2 7 4 :=
  column_ok (s:=7) (j:=4) (p:=rad2_3_4) rfl rfl (n2_3_4_ok rad2_3_4) (by decide) tested2_3_4

private def rad2_1_6 : Rad := ⟨3,8,240⟩
private theorem tested2_1_6 :
    column rad2_1_6 denom14 7 2 6 (n2_1_6 rad2_1_6) raw14 = true := by decide +kernel
theorem check2_1_6 : ColOK table14 2 7 6 :=
  column_ok (s:=7) (j:=6) (p:=rad2_1_6) rfl rfl (n2_1_6_ok rad2_1_6) (by decide) tested2_1_6

private def rad2_8_0 : Rad := ⟨10,2,240⟩
private theorem tested2_8_0 :
    column rad2_8_0 denom14 8 2 0 (n2_8_0 rad2_8_0) raw14 = true := by decide +kernel
theorem check2_8_0 : ColOK table14 2 8 0 :=
  column_ok (s:=8) (j:=0) (p:=rad2_8_0) rfl rfl (n2_8_0_ok rad2_8_0) (by decide) tested2_8_0

private def rad2_6_2 : Rad := ⟨8,4,240⟩
private theorem tested2_6_2 :
    column rad2_6_2 denom14 8 2 2 (n2_6_2 rad2_6_2) raw14 = true := by decide +kernel
theorem check2_6_2 : ColOK table14 2 8 2 :=
  column_ok (s:=8) (j:=2) (p:=rad2_6_2) rfl rfl (n2_6_2_ok rad2_6_2) (by decide) tested2_6_2

private def rad2_4_4 : Rad := ⟨6,6,240⟩
private theorem tested2_4_4 :
    column rad2_4_4 denom14 8 2 4 (n2_4_4 rad2_4_4) raw14 = true := by decide +kernel
theorem check2_4_4 : ColOK table14 2 8 4 :=
  column_ok (s:=8) (j:=4) (p:=rad2_4_4) rfl rfl (n2_4_4_ok rad2_4_4) (by decide) tested2_4_4

private def rad2_2_6 : Rad := ⟨4,8,240⟩
private theorem tested2_2_6 :
    column rad2_2_6 denom14 8 2 6 (n2_2_6 rad2_2_6) raw14 = true := by decide +kernel
theorem check2_2_6 : ColOK table14 2 8 6 :=
  column_ok (s:=8) (j:=6) (p:=rad2_2_6) rfl rfl (n2_2_6_ok rad2_2_6) (by decide) tested2_2_6

private def rad2_0_8 : Rad := ⟨2,10,240⟩
private theorem tested2_0_8 :
    column rad2_0_8 denom14 8 2 8 (n2_0_8 rad2_0_8) raw14 = true := by decide +kernel
theorem check2_0_8 : ColOK table14 2 8 8 :=
  column_ok (s:=8) (j:=8) (p:=rad2_0_8) rfl rfl (n2_0_8_ok rad2_0_8) (by decide) tested2_0_8

private def rad2_9_0 : Rad := ⟨11,2,240⟩
private theorem tested2_9_0 :
    column rad2_9_0 denom14 9 2 0 (n2_9_0 rad2_9_0) raw14 = true := by decide +kernel
theorem check2_9_0 : ColOK table14 2 9 0 :=
  column_ok (s:=9) (j:=0) (p:=rad2_9_0) rfl rfl (n2_9_0_ok rad2_9_0) (by decide) tested2_9_0

private def rad2_7_2 : Rad := ⟨9,4,240⟩
private theorem tested2_7_2 :
    column rad2_7_2 denom14 9 2 2 (n2_7_2 rad2_7_2) raw14 = true := by decide +kernel
theorem check2_7_2 : ColOK table14 2 9 2 :=
  column_ok (s:=9) (j:=2) (p:=rad2_7_2) rfl rfl (n2_7_2_ok rad2_7_2) (by decide) tested2_7_2

private def rad2_5_4 : Rad := ⟨7,6,240⟩
private theorem tested2_5_4 :
    column rad2_5_4 denom14 9 2 4 (n2_5_4 rad2_5_4) raw14 = true := by decide +kernel
theorem check2_5_4 : ColOK table14 2 9 4 :=
  column_ok (s:=9) (j:=4) (p:=rad2_5_4) rfl rfl (n2_5_4_ok rad2_5_4) (by decide) tested2_5_4

private def rad2_3_6 : Rad := ⟨5,8,240⟩
private theorem tested2_3_6 :
    column rad2_3_6 denom14 9 2 6 (n2_3_6 rad2_3_6) raw14 = true := by decide +kernel
theorem check2_3_6 : ColOK table14 2 9 6 :=
  column_ok (s:=9) (j:=6) (p:=rad2_3_6) rfl rfl (n2_3_6_ok rad2_3_6) (by decide) tested2_3_6

private def rad2_1_8 : Rad := ⟨3,10,240⟩
private theorem tested2_1_8 :
    column rad2_1_8 denom14 9 2 8 (n2_1_8 rad2_1_8) raw14 = true := by decide +kernel
theorem check2_1_8 : ColOK table14 2 9 8 :=
  column_ok (s:=9) (j:=8) (p:=rad2_1_8) rfl rfl (n2_1_8_ok rad2_1_8) (by decide) tested2_1_8

private def rad2_10_0 : Rad := ⟨12,2,240⟩
private theorem tested2_10_0 :
    column rad2_10_0 denom14 10 2 0 (n2_10_0 rad2_10_0) raw14 = true := by decide +kernel
theorem check2_10_0 : ColOK table14 2 10 0 :=
  column_ok (s:=10) (j:=0) (p:=rad2_10_0) rfl rfl (n2_10_0_ok rad2_10_0) (by decide) tested2_10_0

private def rad2_8_2 : Rad := ⟨10,4,240⟩
private theorem tested2_8_2 :
    column rad2_8_2 denom14 10 2 2 (n2_8_2 rad2_8_2) raw14 = true := by decide +kernel
theorem check2_8_2 : ColOK table14 2 10 2 :=
  column_ok (s:=10) (j:=2) (p:=rad2_8_2) rfl rfl (n2_8_2_ok rad2_8_2) (by decide) tested2_8_2

private def rad2_6_4 : Rad := ⟨8,6,240⟩
private theorem tested2_6_4 :
    column rad2_6_4 denom14 10 2 4 (n2_6_4 rad2_6_4) raw14 = true := by decide +kernel
theorem check2_6_4 : ColOK table14 2 10 4 :=
  column_ok (s:=10) (j:=4) (p:=rad2_6_4) rfl rfl (n2_6_4_ok rad2_6_4) (by decide) tested2_6_4

private def rad2_4_6 : Rad := ⟨6,8,240⟩
private theorem tested2_4_6 :
    column rad2_4_6 denom14 10 2 6 (n2_4_6 rad2_4_6) raw14 = true := by decide +kernel
theorem check2_4_6 : ColOK table14 2 10 6 :=
  column_ok (s:=10) (j:=6) (p:=rad2_4_6) rfl rfl (n2_4_6_ok rad2_4_6) (by decide) tested2_4_6

private def rad2_2_8 : Rad := ⟨4,10,240⟩
private theorem tested2_2_8 :
    column rad2_2_8 denom14 10 2 8 (n2_2_8 rad2_2_8) raw14 = true := by decide +kernel
theorem check2_2_8 : ColOK table14 2 10 8 :=
  column_ok (s:=10) (j:=8) (p:=rad2_2_8) rfl rfl (n2_2_8_ok rad2_2_8) (by decide) tested2_2_8

private def rad2_0_10 : Rad := ⟨2,12,240⟩
private theorem tested2_0_10 :
    column rad2_0_10 denom14 10 2 10 (n2_0_10 rad2_0_10) raw14 = true := by decide +kernel
theorem check2_0_10 : ColOK table14 2 10 10 :=
  column_ok (s:=10) (j:=10) (p:=rad2_0_10) rfl rfl (n2_0_10_ok rad2_0_10) (by decide) tested2_0_10

#print axioms check2_0_10
end D4.Spin.Digits.Batches
