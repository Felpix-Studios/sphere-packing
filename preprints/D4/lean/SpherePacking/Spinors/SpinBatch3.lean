import SpinColumnProof
import SpinNodes
import SpinData

namespace D4.Spin.Digits.Batches
open Sparse Nodes
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private def rad3_0_1 : Rad := ⟨3,4,240⟩
private theorem tested3_0_1 :
    column rad3_0_1 denom14 1 3 1 (n3_0_1 rad3_0_1) raw14 = true := by decide +kernel
theorem check3_0_1 : ColOK table14 3 1 1 :=
  column_ok (s:=1) (j:=1) (p:=rad3_0_1) rfl rfl (n3_0_1_ok rad3_0_1) (by decide) tested3_0_1

private def rad3_1_1 : Rad := ⟨4,4,240⟩
private theorem tested3_1_1 :
    column rad3_1_1 denom14 2 3 1 (n3_1_1 rad3_1_1) raw14 = true := by decide +kernel
theorem check3_1_1 : ColOK table14 3 2 1 :=
  column_ok (s:=2) (j:=1) (p:=rad3_1_1) rfl rfl (n3_1_1_ok rad3_1_1) (by decide) tested3_1_1

private def rad3_2_1 : Rad := ⟨5,4,240⟩
private theorem tested3_2_1 :
    column rad3_2_1 denom14 3 3 1 (n3_2_1 rad3_2_1) raw14 = true := by decide +kernel
theorem check3_2_1 : ColOK table14 3 3 1 :=
  column_ok (s:=3) (j:=1) (p:=rad3_2_1) rfl rfl (n3_2_1_ok rad3_2_1) (by decide) tested3_2_1

private def rad3_0_3 : Rad := ⟨3,6,240⟩
private theorem tested3_0_3 :
    column rad3_0_3 denom14 3 3 3 (n3_0_3 rad3_0_3) raw14 = true := by decide +kernel
theorem check3_0_3 : ColOK table14 3 3 3 :=
  column_ok (s:=3) (j:=3) (p:=rad3_0_3) rfl rfl (n3_0_3_ok rad3_0_3) (by decide) tested3_0_3

private def rad3_3_1 : Rad := ⟨6,4,240⟩
private theorem tested3_3_1 :
    column rad3_3_1 denom14 4 3 1 (n3_3_1 rad3_3_1) raw14 = true := by decide +kernel
theorem check3_3_1 : ColOK table14 3 4 1 :=
  column_ok (s:=4) (j:=1) (p:=rad3_3_1) rfl rfl (n3_3_1_ok rad3_3_1) (by decide) tested3_3_1

private def rad3_1_3 : Rad := ⟨4,6,240⟩
private theorem tested3_1_3 :
    column rad3_1_3 denom14 4 3 3 (n3_1_3 rad3_1_3) raw14 = true := by decide +kernel
theorem check3_1_3 : ColOK table14 3 4 3 :=
  column_ok (s:=4) (j:=3) (p:=rad3_1_3) rfl rfl (n3_1_3_ok rad3_1_3) (by decide) tested3_1_3

private def rad3_4_1 : Rad := ⟨7,4,240⟩
private theorem tested3_4_1 :
    column rad3_4_1 denom14 5 3 1 (n3_4_1 rad3_4_1) raw14 = true := by decide +kernel
theorem check3_4_1 : ColOK table14 3 5 1 :=
  column_ok (s:=5) (j:=1) (p:=rad3_4_1) rfl rfl (n3_4_1_ok rad3_4_1) (by decide) tested3_4_1

private def rad3_2_3 : Rad := ⟨5,6,240⟩
private theorem tested3_2_3 :
    column rad3_2_3 denom14 5 3 3 (n3_2_3 rad3_2_3) raw14 = true := by decide +kernel
theorem check3_2_3 : ColOK table14 3 5 3 :=
  column_ok (s:=5) (j:=3) (p:=rad3_2_3) rfl rfl (n3_2_3_ok rad3_2_3) (by decide) tested3_2_3

private def rad3_0_5 : Rad := ⟨3,8,240⟩
private theorem tested3_0_5 :
    column rad3_0_5 denom14 5 3 5 (n3_0_5 rad3_0_5) raw14 = true := by decide +kernel
theorem check3_0_5 : ColOK table14 3 5 5 :=
  column_ok (s:=5) (j:=5) (p:=rad3_0_5) rfl rfl (n3_0_5_ok rad3_0_5) (by decide) tested3_0_5

private def rad3_5_1 : Rad := ⟨8,4,240⟩
private theorem tested3_5_1 :
    column rad3_5_1 denom14 6 3 1 (n3_5_1 rad3_5_1) raw14 = true := by decide +kernel
theorem check3_5_1 : ColOK table14 3 6 1 :=
  column_ok (s:=6) (j:=1) (p:=rad3_5_1) rfl rfl (n3_5_1_ok rad3_5_1) (by decide) tested3_5_1

private def rad3_3_3 : Rad := ⟨6,6,240⟩
private theorem tested3_3_3 :
    column rad3_3_3 denom14 6 3 3 (n3_3_3 rad3_3_3) raw14 = true := by decide +kernel
theorem check3_3_3 : ColOK table14 3 6 3 :=
  column_ok (s:=6) (j:=3) (p:=rad3_3_3) rfl rfl (n3_3_3_ok rad3_3_3) (by decide) tested3_3_3

private def rad3_1_5 : Rad := ⟨4,8,240⟩
private theorem tested3_1_5 :
    column rad3_1_5 denom14 6 3 5 (n3_1_5 rad3_1_5) raw14 = true := by decide +kernel
theorem check3_1_5 : ColOK table14 3 6 5 :=
  column_ok (s:=6) (j:=5) (p:=rad3_1_5) rfl rfl (n3_1_5_ok rad3_1_5) (by decide) tested3_1_5

private def rad3_6_1 : Rad := ⟨9,4,240⟩
private theorem tested3_6_1 :
    column rad3_6_1 denom14 7 3 1 (n3_6_1 rad3_6_1) raw14 = true := by decide +kernel
theorem check3_6_1 : ColOK table14 3 7 1 :=
  column_ok (s:=7) (j:=1) (p:=rad3_6_1) rfl rfl (n3_6_1_ok rad3_6_1) (by decide) tested3_6_1

private def rad3_4_3 : Rad := ⟨7,6,240⟩
private theorem tested3_4_3 :
    column rad3_4_3 denom14 7 3 3 (n3_4_3 rad3_4_3) raw14 = true := by decide +kernel
theorem check3_4_3 : ColOK table14 3 7 3 :=
  column_ok (s:=7) (j:=3) (p:=rad3_4_3) rfl rfl (n3_4_3_ok rad3_4_3) (by decide) tested3_4_3

private def rad3_2_5 : Rad := ⟨5,8,240⟩
private theorem tested3_2_5 :
    column rad3_2_5 denom14 7 3 5 (n3_2_5 rad3_2_5) raw14 = true := by decide +kernel
theorem check3_2_5 : ColOK table14 3 7 5 :=
  column_ok (s:=7) (j:=5) (p:=rad3_2_5) rfl rfl (n3_2_5_ok rad3_2_5) (by decide) tested3_2_5

private def rad3_0_7 : Rad := ⟨3,10,240⟩
private theorem tested3_0_7 :
    column rad3_0_7 denom14 7 3 7 (n3_0_7 rad3_0_7) raw14 = true := by decide +kernel
theorem check3_0_7 : ColOK table14 3 7 7 :=
  column_ok (s:=7) (j:=7) (p:=rad3_0_7) rfl rfl (n3_0_7_ok rad3_0_7) (by decide) tested3_0_7

private def rad3_7_1 : Rad := ⟨10,4,240⟩
private theorem tested3_7_1 :
    column rad3_7_1 denom14 8 3 1 (n3_7_1 rad3_7_1) raw14 = true := by decide +kernel
theorem check3_7_1 : ColOK table14 3 8 1 :=
  column_ok (s:=8) (j:=1) (p:=rad3_7_1) rfl rfl (n3_7_1_ok rad3_7_1) (by decide) tested3_7_1

private def rad3_5_3 : Rad := ⟨8,6,240⟩
private theorem tested3_5_3 :
    column rad3_5_3 denom14 8 3 3 (n3_5_3 rad3_5_3) raw14 = true := by decide +kernel
theorem check3_5_3 : ColOK table14 3 8 3 :=
  column_ok (s:=8) (j:=3) (p:=rad3_5_3) rfl rfl (n3_5_3_ok rad3_5_3) (by decide) tested3_5_3

private def rad3_3_5 : Rad := ⟨6,8,240⟩
private theorem tested3_3_5 :
    column rad3_3_5 denom14 8 3 5 (n3_3_5 rad3_3_5) raw14 = true := by decide +kernel
theorem check3_3_5 : ColOK table14 3 8 5 :=
  column_ok (s:=8) (j:=5) (p:=rad3_3_5) rfl rfl (n3_3_5_ok rad3_3_5) (by decide) tested3_3_5

private def rad3_1_7 : Rad := ⟨4,10,240⟩
private theorem tested3_1_7 :
    column rad3_1_7 denom14 8 3 7 (n3_1_7 rad3_1_7) raw14 = true := by decide +kernel
theorem check3_1_7 : ColOK table14 3 8 7 :=
  column_ok (s:=8) (j:=7) (p:=rad3_1_7) rfl rfl (n3_1_7_ok rad3_1_7) (by decide) tested3_1_7

private def rad4_0_0 : Rad := ⟨4,4,240⟩
private theorem tested4_0_0 :
    column rad4_0_0 denom14 0 4 0 (n4_0_0 rad4_0_0) raw14 = true := by decide +kernel
theorem check4_0_0 : ColOK table14 4 0 0 :=
  column_ok (s:=0) (j:=0) (p:=rad4_0_0) rfl rfl (n4_0_0_ok rad4_0_0) (by decide) tested4_0_0

private def rad4_1_0 : Rad := ⟨5,4,240⟩
private theorem tested4_1_0 :
    column rad4_1_0 denom14 1 4 0 (n4_1_0 rad4_1_0) raw14 = true := by decide +kernel
theorem check4_1_0 : ColOK table14 4 1 0 :=
  column_ok (s:=1) (j:=0) (p:=rad4_1_0) rfl rfl (n4_1_0_ok rad4_1_0) (by decide) tested4_1_0

private def rad4_2_0 : Rad := ⟨6,4,240⟩
private theorem tested4_2_0 :
    column rad4_2_0 denom14 2 4 0 (n4_2_0 rad4_2_0) raw14 = true := by decide +kernel
theorem check4_2_0 : ColOK table14 4 2 0 :=
  column_ok (s:=2) (j:=0) (p:=rad4_2_0) rfl rfl (n4_2_0_ok rad4_2_0) (by decide) tested4_2_0

private def rad4_0_2 : Rad := ⟨4,6,240⟩
private theorem tested4_0_2 :
    column rad4_0_2 denom14 2 4 2 (n4_0_2 rad4_0_2) raw14 = true := by decide +kernel
theorem check4_0_2 : ColOK table14 4 2 2 :=
  column_ok (s:=2) (j:=2) (p:=rad4_0_2) rfl rfl (n4_0_2_ok rad4_0_2) (by decide) tested4_0_2

private def rad4_3_0 : Rad := ⟨7,4,240⟩
private theorem tested4_3_0 :
    column rad4_3_0 denom14 3 4 0 (n4_3_0 rad4_3_0) raw14 = true := by decide +kernel
theorem check4_3_0 : ColOK table14 4 3 0 :=
  column_ok (s:=3) (j:=0) (p:=rad4_3_0) rfl rfl (n4_3_0_ok rad4_3_0) (by decide) tested4_3_0

private def rad4_1_2 : Rad := ⟨5,6,240⟩
private theorem tested4_1_2 :
    column rad4_1_2 denom14 3 4 2 (n4_1_2 rad4_1_2) raw14 = true := by decide +kernel
theorem check4_1_2 : ColOK table14 4 3 2 :=
  column_ok (s:=3) (j:=2) (p:=rad4_1_2) rfl rfl (n4_1_2_ok rad4_1_2) (by decide) tested4_1_2

private def rad4_4_0 : Rad := ⟨8,4,240⟩
private theorem tested4_4_0 :
    column rad4_4_0 denom14 4 4 0 (n4_4_0 rad4_4_0) raw14 = true := by decide +kernel
theorem check4_4_0 : ColOK table14 4 4 0 :=
  column_ok (s:=4) (j:=0) (p:=rad4_4_0) rfl rfl (n4_4_0_ok rad4_4_0) (by decide) tested4_4_0

private def rad4_2_2 : Rad := ⟨6,6,240⟩
private theorem tested4_2_2 :
    column rad4_2_2 denom14 4 4 2 (n4_2_2 rad4_2_2) raw14 = true := by decide +kernel
theorem check4_2_2 : ColOK table14 4 4 2 :=
  column_ok (s:=4) (j:=2) (p:=rad4_2_2) rfl rfl (n4_2_2_ok rad4_2_2) (by decide) tested4_2_2

private def rad4_0_4 : Rad := ⟨4,8,240⟩
private theorem tested4_0_4 :
    column rad4_0_4 denom14 4 4 4 (n4_0_4 rad4_0_4) raw14 = true := by decide +kernel
theorem check4_0_4 : ColOK table14 4 4 4 :=
  column_ok (s:=4) (j:=4) (p:=rad4_0_4) rfl rfl (n4_0_4_ok rad4_0_4) (by decide) tested4_0_4

private def rad4_5_0 : Rad := ⟨9,4,240⟩
private theorem tested4_5_0 :
    column rad4_5_0 denom14 5 4 0 (n4_5_0 rad4_5_0) raw14 = true := by decide +kernel
theorem check4_5_0 : ColOK table14 4 5 0 :=
  column_ok (s:=5) (j:=0) (p:=rad4_5_0) rfl rfl (n4_5_0_ok rad4_5_0) (by decide) tested4_5_0

private def rad4_3_2 : Rad := ⟨7,6,240⟩
private theorem tested4_3_2 :
    column rad4_3_2 denom14 5 4 2 (n4_3_2 rad4_3_2) raw14 = true := by decide +kernel
theorem check4_3_2 : ColOK table14 4 5 2 :=
  column_ok (s:=5) (j:=2) (p:=rad4_3_2) rfl rfl (n4_3_2_ok rad4_3_2) (by decide) tested4_3_2

private def rad4_1_4 : Rad := ⟨5,8,240⟩
private theorem tested4_1_4 :
    column rad4_1_4 denom14 5 4 4 (n4_1_4 rad4_1_4) raw14 = true := by decide +kernel
theorem check4_1_4 : ColOK table14 4 5 4 :=
  column_ok (s:=5) (j:=4) (p:=rad4_1_4) rfl rfl (n4_1_4_ok rad4_1_4) (by decide) tested4_1_4

private def rad4_6_0 : Rad := ⟨10,4,240⟩
private theorem tested4_6_0 :
    column rad4_6_0 denom14 6 4 0 (n4_6_0 rad4_6_0) raw14 = true := by decide +kernel
theorem check4_6_0 : ColOK table14 4 6 0 :=
  column_ok (s:=6) (j:=0) (p:=rad4_6_0) rfl rfl (n4_6_0_ok rad4_6_0) (by decide) tested4_6_0

private def rad4_4_2 : Rad := ⟨8,6,240⟩
private theorem tested4_4_2 :
    column rad4_4_2 denom14 6 4 2 (n4_4_2 rad4_4_2) raw14 = true := by decide +kernel
theorem check4_4_2 : ColOK table14 4 6 2 :=
  column_ok (s:=6) (j:=2) (p:=rad4_4_2) rfl rfl (n4_4_2_ok rad4_4_2) (by decide) tested4_4_2

private def rad4_2_4 : Rad := ⟨6,8,240⟩
private theorem tested4_2_4 :
    column rad4_2_4 denom14 6 4 4 (n4_2_4 rad4_2_4) raw14 = true := by decide +kernel
theorem check4_2_4 : ColOK table14 4 6 4 :=
  column_ok (s:=6) (j:=4) (p:=rad4_2_4) rfl rfl (n4_2_4_ok rad4_2_4) (by decide) tested4_2_4

private def rad4_0_6 : Rad := ⟨4,10,240⟩
private theorem tested4_0_6 :
    column rad4_0_6 denom14 6 4 6 (n4_0_6 rad4_0_6) raw14 = true := by decide +kernel
theorem check4_0_6 : ColOK table14 4 6 6 :=
  column_ok (s:=6) (j:=6) (p:=rad4_0_6) rfl rfl (n4_0_6_ok rad4_0_6) (by decide) tested4_0_6

private def rad5_0_1 : Rad := ⟨5,6,240⟩
private theorem tested5_0_1 :
    column rad5_0_1 denom14 1 5 1 (n5_0_1 rad5_0_1) raw14 = true := by decide +kernel
theorem check5_0_1 : ColOK table14 5 1 1 :=
  column_ok (s:=1) (j:=1) (p:=rad5_0_1) rfl rfl (n5_0_1_ok rad5_0_1) (by decide) tested5_0_1

private def rad5_1_1 : Rad := ⟨6,6,240⟩
private theorem tested5_1_1 :
    column rad5_1_1 denom14 2 5 1 (n5_1_1 rad5_1_1) raw14 = true := by decide +kernel
theorem check5_1_1 : ColOK table14 5 2 1 :=
  column_ok (s:=2) (j:=1) (p:=rad5_1_1) rfl rfl (n5_1_1_ok rad5_1_1) (by decide) tested5_1_1

private def rad5_2_1 : Rad := ⟨7,6,240⟩
private theorem tested5_2_1 :
    column rad5_2_1 denom14 3 5 1 (n5_2_1 rad5_2_1) raw14 = true := by decide +kernel
theorem check5_2_1 : ColOK table14 5 3 1 :=
  column_ok (s:=3) (j:=1) (p:=rad5_2_1) rfl rfl (n5_2_1_ok rad5_2_1) (by decide) tested5_2_1

private def rad5_0_3 : Rad := ⟨5,8,240⟩
private theorem tested5_0_3 :
    column rad5_0_3 denom14 3 5 3 (n5_0_3 rad5_0_3) raw14 = true := by decide +kernel
theorem check5_0_3 : ColOK table14 5 3 3 :=
  column_ok (s:=3) (j:=3) (p:=rad5_0_3) rfl rfl (n5_0_3_ok rad5_0_3) (by decide) tested5_0_3

private def rad5_3_1 : Rad := ⟨8,6,240⟩
private theorem tested5_3_1 :
    column rad5_3_1 denom14 4 5 1 (n5_3_1 rad5_3_1) raw14 = true := by decide +kernel
theorem check5_3_1 : ColOK table14 5 4 1 :=
  column_ok (s:=4) (j:=1) (p:=rad5_3_1) rfl rfl (n5_3_1_ok rad5_3_1) (by decide) tested5_3_1

private def rad5_1_3 : Rad := ⟨6,8,240⟩
private theorem tested5_1_3 :
    column rad5_1_3 denom14 4 5 3 (n5_1_3 rad5_1_3) raw14 = true := by decide +kernel
theorem check5_1_3 : ColOK table14 5 4 3 :=
  column_ok (s:=4) (j:=3) (p:=rad5_1_3) rfl rfl (n5_1_3_ok rad5_1_3) (by decide) tested5_1_3

private def rad6_0_0 : Rad := ⟨6,6,240⟩
private theorem tested6_0_0 :
    column rad6_0_0 denom14 0 6 0 (n6_0_0 rad6_0_0) raw14 = true := by decide +kernel
theorem check6_0_0 : ColOK table14 6 0 0 :=
  column_ok (s:=0) (j:=0) (p:=rad6_0_0) rfl rfl (n6_0_0_ok rad6_0_0) (by decide) tested6_0_0

private def rad6_1_0 : Rad := ⟨7,6,240⟩
private theorem tested6_1_0 :
    column rad6_1_0 denom14 1 6 0 (n6_1_0 rad6_1_0) raw14 = true := by decide +kernel
theorem check6_1_0 : ColOK table14 6 1 0 :=
  column_ok (s:=1) (j:=0) (p:=rad6_1_0) rfl rfl (n6_1_0_ok rad6_1_0) (by decide) tested6_1_0

private def rad6_2_0 : Rad := ⟨8,6,240⟩
private theorem tested6_2_0 :
    column rad6_2_0 denom14 2 6 0 (n6_2_0 rad6_2_0) raw14 = true := by decide +kernel
theorem check6_2_0 : ColOK table14 6 2 0 :=
  column_ok (s:=2) (j:=0) (p:=rad6_2_0) rfl rfl (n6_2_0_ok rad6_2_0) (by decide) tested6_2_0

private def rad6_0_2 : Rad := ⟨6,8,240⟩
private theorem tested6_0_2 :
    column rad6_0_2 denom14 2 6 2 (n6_0_2 rad6_0_2) raw14 = true := by decide +kernel
theorem check6_0_2 : ColOK table14 6 2 2 :=
  column_ok (s:=2) (j:=2) (p:=rad6_0_2) rfl rfl (n6_0_2_ok rad6_0_2) (by decide) tested6_0_2

#print axioms check6_0_2
end D4.Spin.Digits.Batches
