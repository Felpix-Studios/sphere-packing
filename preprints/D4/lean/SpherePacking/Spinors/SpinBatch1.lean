import SpinColumnProof
import SpinNodes
import SpinData

namespace D4.Spin.Digits.Batches
open Sparse Nodes
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private def rad1_0_1 : Rad := ⟨1,2,240⟩
private theorem tested1_0_1 :
    column rad1_0_1 denom14 1 1 1 (n1_0_1 rad1_0_1) raw14 = true := by decide +kernel
theorem check1_0_1 : ColOK table14 1 1 1 :=
  column_ok (s:=1) (j:=1) (p:=rad1_0_1) rfl rfl (n1_0_1_ok rad1_0_1) (by decide) tested1_0_1

private def rad1_1_1 : Rad := ⟨2,2,240⟩
private theorem tested1_1_1 :
    column rad1_1_1 denom14 2 1 1 (n1_1_1 rad1_1_1) raw14 = true := by decide +kernel
theorem check1_1_1 : ColOK table14 1 2 1 :=
  column_ok (s:=2) (j:=1) (p:=rad1_1_1) rfl rfl (n1_1_1_ok rad1_1_1) (by decide) tested1_1_1

private def rad1_2_1 : Rad := ⟨3,2,240⟩
private theorem tested1_2_1 :
    column rad1_2_1 denom14 3 1 1 (n1_2_1 rad1_2_1) raw14 = true := by decide +kernel
theorem check1_2_1 : ColOK table14 1 3 1 :=
  column_ok (s:=3) (j:=1) (p:=rad1_2_1) rfl rfl (n1_2_1_ok rad1_2_1) (by decide) tested1_2_1

private def rad1_0_3 : Rad := ⟨1,4,240⟩
private theorem tested1_0_3 :
    column rad1_0_3 denom14 3 1 3 (n1_0_3 rad1_0_3) raw14 = true := by decide +kernel
theorem check1_0_3 : ColOK table14 1 3 3 :=
  column_ok (s:=3) (j:=3) (p:=rad1_0_3) rfl rfl (n1_0_3_ok rad1_0_3) (by decide) tested1_0_3

private def rad1_3_1 : Rad := ⟨4,2,240⟩
private theorem tested1_3_1 :
    column rad1_3_1 denom14 4 1 1 (n1_3_1 rad1_3_1) raw14 = true := by decide +kernel
theorem check1_3_1 : ColOK table14 1 4 1 :=
  column_ok (s:=4) (j:=1) (p:=rad1_3_1) rfl rfl (n1_3_1_ok rad1_3_1) (by decide) tested1_3_1

private def rad1_1_3 : Rad := ⟨2,4,240⟩
private theorem tested1_1_3 :
    column rad1_1_3 denom14 4 1 3 (n1_1_3 rad1_1_3) raw14 = true := by decide +kernel
theorem check1_1_3 : ColOK table14 1 4 3 :=
  column_ok (s:=4) (j:=3) (p:=rad1_1_3) rfl rfl (n1_1_3_ok rad1_1_3) (by decide) tested1_1_3

private def rad1_4_1 : Rad := ⟨5,2,240⟩
private theorem tested1_4_1 :
    column rad1_4_1 denom14 5 1 1 (n1_4_1 rad1_4_1) raw14 = true := by decide +kernel
theorem check1_4_1 : ColOK table14 1 5 1 :=
  column_ok (s:=5) (j:=1) (p:=rad1_4_1) rfl rfl (n1_4_1_ok rad1_4_1) (by decide) tested1_4_1

private def rad1_2_3 : Rad := ⟨3,4,240⟩
private theorem tested1_2_3 :
    column rad1_2_3 denom14 5 1 3 (n1_2_3 rad1_2_3) raw14 = true := by decide +kernel
theorem check1_2_3 : ColOK table14 1 5 3 :=
  column_ok (s:=5) (j:=3) (p:=rad1_2_3) rfl rfl (n1_2_3_ok rad1_2_3) (by decide) tested1_2_3

private def rad1_0_5 : Rad := ⟨1,6,240⟩
private theorem tested1_0_5 :
    column rad1_0_5 denom14 5 1 5 (n1_0_5 rad1_0_5) raw14 = true := by decide +kernel
theorem check1_0_5 : ColOK table14 1 5 5 :=
  column_ok (s:=5) (j:=5) (p:=rad1_0_5) rfl rfl (n1_0_5_ok rad1_0_5) (by decide) tested1_0_5

private def rad1_5_1 : Rad := ⟨6,2,240⟩
private theorem tested1_5_1 :
    column rad1_5_1 denom14 6 1 1 (n1_5_1 rad1_5_1) raw14 = true := by decide +kernel
theorem check1_5_1 : ColOK table14 1 6 1 :=
  column_ok (s:=6) (j:=1) (p:=rad1_5_1) rfl rfl (n1_5_1_ok rad1_5_1) (by decide) tested1_5_1

private def rad1_3_3 : Rad := ⟨4,4,240⟩
private theorem tested1_3_3 :
    column rad1_3_3 denom14 6 1 3 (n1_3_3 rad1_3_3) raw14 = true := by decide +kernel
theorem check1_3_3 : ColOK table14 1 6 3 :=
  column_ok (s:=6) (j:=3) (p:=rad1_3_3) rfl rfl (n1_3_3_ok rad1_3_3) (by decide) tested1_3_3

private def rad1_1_5 : Rad := ⟨2,6,240⟩
private theorem tested1_1_5 :
    column rad1_1_5 denom14 6 1 5 (n1_1_5 rad1_1_5) raw14 = true := by decide +kernel
theorem check1_1_5 : ColOK table14 1 6 5 :=
  column_ok (s:=6) (j:=5) (p:=rad1_1_5) rfl rfl (n1_1_5_ok rad1_1_5) (by decide) tested1_1_5

private def rad1_6_1 : Rad := ⟨7,2,240⟩
private theorem tested1_6_1 :
    column rad1_6_1 denom14 7 1 1 (n1_6_1 rad1_6_1) raw14 = true := by decide +kernel
theorem check1_6_1 : ColOK table14 1 7 1 :=
  column_ok (s:=7) (j:=1) (p:=rad1_6_1) rfl rfl (n1_6_1_ok rad1_6_1) (by decide) tested1_6_1

private def rad1_4_3 : Rad := ⟨5,4,240⟩
private theorem tested1_4_3 :
    column rad1_4_3 denom14 7 1 3 (n1_4_3 rad1_4_3) raw14 = true := by decide +kernel
theorem check1_4_3 : ColOK table14 1 7 3 :=
  column_ok (s:=7) (j:=3) (p:=rad1_4_3) rfl rfl (n1_4_3_ok rad1_4_3) (by decide) tested1_4_3

private def rad1_2_5 : Rad := ⟨3,6,240⟩
private theorem tested1_2_5 :
    column rad1_2_5 denom14 7 1 5 (n1_2_5 rad1_2_5) raw14 = true := by decide +kernel
theorem check1_2_5 : ColOK table14 1 7 5 :=
  column_ok (s:=7) (j:=5) (p:=rad1_2_5) rfl rfl (n1_2_5_ok rad1_2_5) (by decide) tested1_2_5

private def rad1_0_7 : Rad := ⟨1,8,240⟩
private theorem tested1_0_7 :
    column rad1_0_7 denom14 7 1 7 (n1_0_7 rad1_0_7) raw14 = true := by decide +kernel
theorem check1_0_7 : ColOK table14 1 7 7 :=
  column_ok (s:=7) (j:=7) (p:=rad1_0_7) rfl rfl (n1_0_7_ok rad1_0_7) (by decide) tested1_0_7

private def rad1_7_1 : Rad := ⟨8,2,240⟩
private theorem tested1_7_1 :
    column rad1_7_1 denom14 8 1 1 (n1_7_1 rad1_7_1) raw14 = true := by decide +kernel
theorem check1_7_1 : ColOK table14 1 8 1 :=
  column_ok (s:=8) (j:=1) (p:=rad1_7_1) rfl rfl (n1_7_1_ok rad1_7_1) (by decide) tested1_7_1

private def rad1_5_3 : Rad := ⟨6,4,240⟩
private theorem tested1_5_3 :
    column rad1_5_3 denom14 8 1 3 (n1_5_3 rad1_5_3) raw14 = true := by decide +kernel
theorem check1_5_3 : ColOK table14 1 8 3 :=
  column_ok (s:=8) (j:=3) (p:=rad1_5_3) rfl rfl (n1_5_3_ok rad1_5_3) (by decide) tested1_5_3

private def rad1_3_5 : Rad := ⟨4,6,240⟩
private theorem tested1_3_5 :
    column rad1_3_5 denom14 8 1 5 (n1_3_5 rad1_3_5) raw14 = true := by decide +kernel
theorem check1_3_5 : ColOK table14 1 8 5 :=
  column_ok (s:=8) (j:=5) (p:=rad1_3_5) rfl rfl (n1_3_5_ok rad1_3_5) (by decide) tested1_3_5

private def rad1_1_7 : Rad := ⟨2,8,240⟩
private theorem tested1_1_7 :
    column rad1_1_7 denom14 8 1 7 (n1_1_7 rad1_1_7) raw14 = true := by decide +kernel
theorem check1_1_7 : ColOK table14 1 8 7 :=
  column_ok (s:=8) (j:=7) (p:=rad1_1_7) rfl rfl (n1_1_7_ok rad1_1_7) (by decide) tested1_1_7

private def rad1_8_1 : Rad := ⟨9,2,240⟩
private theorem tested1_8_1 :
    column rad1_8_1 denom14 9 1 1 (n1_8_1 rad1_8_1) raw14 = true := by decide +kernel
theorem check1_8_1 : ColOK table14 1 9 1 :=
  column_ok (s:=9) (j:=1) (p:=rad1_8_1) rfl rfl (n1_8_1_ok rad1_8_1) (by decide) tested1_8_1

private def rad1_6_3 : Rad := ⟨7,4,240⟩
private theorem tested1_6_3 :
    column rad1_6_3 denom14 9 1 3 (n1_6_3 rad1_6_3) raw14 = true := by decide +kernel
theorem check1_6_3 : ColOK table14 1 9 3 :=
  column_ok (s:=9) (j:=3) (p:=rad1_6_3) rfl rfl (n1_6_3_ok rad1_6_3) (by decide) tested1_6_3

private def rad1_4_5 : Rad := ⟨5,6,240⟩
private theorem tested1_4_5 :
    column rad1_4_5 denom14 9 1 5 (n1_4_5 rad1_4_5) raw14 = true := by decide +kernel
theorem check1_4_5 : ColOK table14 1 9 5 :=
  column_ok (s:=9) (j:=5) (p:=rad1_4_5) rfl rfl (n1_4_5_ok rad1_4_5) (by decide) tested1_4_5

private def rad1_2_7 : Rad := ⟨3,8,240⟩
private theorem tested1_2_7 :
    column rad1_2_7 denom14 9 1 7 (n1_2_7 rad1_2_7) raw14 = true := by decide +kernel
theorem check1_2_7 : ColOK table14 1 9 7 :=
  column_ok (s:=9) (j:=7) (p:=rad1_2_7) rfl rfl (n1_2_7_ok rad1_2_7) (by decide) tested1_2_7

private def rad1_0_9 : Rad := ⟨1,10,240⟩
private theorem tested1_0_9 :
    column rad1_0_9 denom14 9 1 9 (n1_0_9 rad1_0_9) raw14 = true := by decide +kernel
theorem check1_0_9 : ColOK table14 1 9 9 :=
  column_ok (s:=9) (j:=9) (p:=rad1_0_9) rfl rfl (n1_0_9_ok rad1_0_9) (by decide) tested1_0_9

private def rad1_9_1 : Rad := ⟨10,2,240⟩
private theorem tested1_9_1 :
    column rad1_9_1 denom14 10 1 1 (n1_9_1 rad1_9_1) raw14 = true := by decide +kernel
theorem check1_9_1 : ColOK table14 1 10 1 :=
  column_ok (s:=10) (j:=1) (p:=rad1_9_1) rfl rfl (n1_9_1_ok rad1_9_1) (by decide) tested1_9_1

private def rad1_7_3 : Rad := ⟨8,4,240⟩
private theorem tested1_7_3 :
    column rad1_7_3 denom14 10 1 3 (n1_7_3 rad1_7_3) raw14 = true := by decide +kernel
theorem check1_7_3 : ColOK table14 1 10 3 :=
  column_ok (s:=10) (j:=3) (p:=rad1_7_3) rfl rfl (n1_7_3_ok rad1_7_3) (by decide) tested1_7_3

private def rad1_5_5 : Rad := ⟨6,6,240⟩
private theorem tested1_5_5 :
    column rad1_5_5 denom14 10 1 5 (n1_5_5 rad1_5_5) raw14 = true := by decide +kernel
theorem check1_5_5 : ColOK table14 1 10 5 :=
  column_ok (s:=10) (j:=5) (p:=rad1_5_5) rfl rfl (n1_5_5_ok rad1_5_5) (by decide) tested1_5_5

private def rad1_3_7 : Rad := ⟨4,8,240⟩
private theorem tested1_3_7 :
    column rad1_3_7 denom14 10 1 7 (n1_3_7 rad1_3_7) raw14 = true := by decide +kernel
theorem check1_3_7 : ColOK table14 1 10 7 :=
  column_ok (s:=10) (j:=7) (p:=rad1_3_7) rfl rfl (n1_3_7_ok rad1_3_7) (by decide) tested1_3_7

private def rad1_1_9 : Rad := ⟨2,10,240⟩
private theorem tested1_1_9 :
    column rad1_1_9 denom14 10 1 9 (n1_1_9 rad1_1_9) raw14 = true := by decide +kernel
theorem check1_1_9 : ColOK table14 1 10 9 :=
  column_ok (s:=10) (j:=9) (p:=rad1_1_9) rfl rfl (n1_1_9_ok rad1_1_9) (by decide) tested1_1_9

private def rad1_10_1 : Rad := ⟨11,2,240⟩
private theorem tested1_10_1 :
    column rad1_10_1 denom14 11 1 1 (n1_10_1 rad1_10_1) raw14 = true := by decide +kernel
theorem check1_10_1 : ColOK table14 1 11 1 :=
  column_ok (s:=11) (j:=1) (p:=rad1_10_1) rfl rfl (n1_10_1_ok rad1_10_1) (by decide) tested1_10_1

private def rad1_8_3 : Rad := ⟨9,4,240⟩
private theorem tested1_8_3 :
    column rad1_8_3 denom14 11 1 3 (n1_8_3 rad1_8_3) raw14 = true := by decide +kernel
theorem check1_8_3 : ColOK table14 1 11 3 :=
  column_ok (s:=11) (j:=3) (p:=rad1_8_3) rfl rfl (n1_8_3_ok rad1_8_3) (by decide) tested1_8_3

private def rad1_6_5 : Rad := ⟨7,6,240⟩
private theorem tested1_6_5 :
    column rad1_6_5 denom14 11 1 5 (n1_6_5 rad1_6_5) raw14 = true := by decide +kernel
theorem check1_6_5 : ColOK table14 1 11 5 :=
  column_ok (s:=11) (j:=5) (p:=rad1_6_5) rfl rfl (n1_6_5_ok rad1_6_5) (by decide) tested1_6_5

private def rad1_4_7 : Rad := ⟨5,8,240⟩
private theorem tested1_4_7 :
    column rad1_4_7 denom14 11 1 7 (n1_4_7 rad1_4_7) raw14 = true := by decide +kernel
theorem check1_4_7 : ColOK table14 1 11 7 :=
  column_ok (s:=11) (j:=7) (p:=rad1_4_7) rfl rfl (n1_4_7_ok rad1_4_7) (by decide) tested1_4_7

private def rad1_2_9 : Rad := ⟨3,10,240⟩
private theorem tested1_2_9 :
    column rad1_2_9 denom14 11 1 9 (n1_2_9 rad1_2_9) raw14 = true := by decide +kernel
theorem check1_2_9 : ColOK table14 1 11 9 :=
  column_ok (s:=11) (j:=9) (p:=rad1_2_9) rfl rfl (n1_2_9_ok rad1_2_9) (by decide) tested1_2_9

private def rad1_0_11 : Rad := ⟨1,12,240⟩
private theorem tested1_0_11 :
    column rad1_0_11 denom14 11 1 11 (n1_0_11 rad1_0_11) raw14 = true := by decide +kernel
theorem check1_0_11 : ColOK table14 1 11 11 :=
  column_ok (s:=11) (j:=11) (p:=rad1_0_11) rfl rfl (n1_0_11_ok rad1_0_11) (by decide) tested1_0_11

private def rad1_11_1 : Rad := ⟨12,2,240⟩
private theorem tested1_11_1 :
    column rad1_11_1 denom14 12 1 1 (n1_11_1 rad1_11_1) raw14 = true := by decide +kernel
theorem check1_11_1 : ColOK table14 1 12 1 :=
  column_ok (s:=12) (j:=1) (p:=rad1_11_1) rfl rfl (n1_11_1_ok rad1_11_1) (by decide) tested1_11_1

private def rad1_9_3 : Rad := ⟨10,4,240⟩
private theorem tested1_9_3 :
    column rad1_9_3 denom14 12 1 3 (n1_9_3 rad1_9_3) raw14 = true := by decide +kernel
theorem check1_9_3 : ColOK table14 1 12 3 :=
  column_ok (s:=12) (j:=3) (p:=rad1_9_3) rfl rfl (n1_9_3_ok rad1_9_3) (by decide) tested1_9_3

private def rad1_7_5 : Rad := ⟨8,6,240⟩
private theorem tested1_7_5 :
    column rad1_7_5 denom14 12 1 5 (n1_7_5 rad1_7_5) raw14 = true := by decide +kernel
theorem check1_7_5 : ColOK table14 1 12 5 :=
  column_ok (s:=12) (j:=5) (p:=rad1_7_5) rfl rfl (n1_7_5_ok rad1_7_5) (by decide) tested1_7_5

private def rad1_5_7 : Rad := ⟨6,8,240⟩
private theorem tested1_5_7 :
    column rad1_5_7 denom14 12 1 7 (n1_5_7 rad1_5_7) raw14 = true := by decide +kernel
theorem check1_5_7 : ColOK table14 1 12 7 :=
  column_ok (s:=12) (j:=7) (p:=rad1_5_7) rfl rfl (n1_5_7_ok rad1_5_7) (by decide) tested1_5_7

private def rad1_3_9 : Rad := ⟨4,10,240⟩
private theorem tested1_3_9 :
    column rad1_3_9 denom14 12 1 9 (n1_3_9 rad1_3_9) raw14 = true := by decide +kernel
theorem check1_3_9 : ColOK table14 1 12 9 :=
  column_ok (s:=12) (j:=9) (p:=rad1_3_9) rfl rfl (n1_3_9_ok rad1_3_9) (by decide) tested1_3_9

private def rad1_1_11 : Rad := ⟨2,12,240⟩
private theorem tested1_1_11 :
    column rad1_1_11 denom14 12 1 11 (n1_1_11 rad1_1_11) raw14 = true := by decide +kernel
theorem check1_1_11 : ColOK table14 1 12 11 :=
  column_ok (s:=12) (j:=11) (p:=rad1_1_11) rfl rfl (n1_1_11_ok rad1_1_11) (by decide) tested1_1_11

#print axioms check1_1_11
end D4.Spin.Digits.Batches
