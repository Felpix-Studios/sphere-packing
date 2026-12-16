import SpinRecCheck

/-! The same smaller recurrence nodes are reused at arbitrary radices. -/
namespace D4.Spin.Digits.Nodes
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def n0_0_1 (p : Rad) : State :=
  recStep p 0 0 1 empty empty unit empty empty empty empty empty empty
theorem n0_0_1_ok (p : Rad) : Node p 0 0 1 (n0_0_1 p) :=
  advance 0 0 1 (by decide)
    (unused rfl) (unused rfl) ((start p).input _)
    (unused rfl) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_2 (p : Rad) : State :=
  recStep p 0 0 2 empty empty (n0_0_1 p) empty empty unit empty empty empty
theorem n0_0_2_ok (p : Rad) : Node p 0 0 2 (n0_0_2 p) :=
  advance 0 0 2 (by decide)
    (unused rfl) (unused rfl) ((n0_0_1_ok p).input _)
    (unused rfl) (unused rfl) ((start p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_3 (p : Rad) : State :=
  recStep p 0 0 3 empty empty (n0_0_2 p) empty empty (n0_0_1 p) empty empty empty
theorem n0_0_3_ok (p : Rad) : Node p 0 0 3 (n0_0_3 p) :=
  advance 0 0 3 (by decide)
    (unused rfl) (unused rfl) ((n0_0_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_1_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_4 (p : Rad) : State :=
  recStep p 0 0 4 empty empty (n0_0_3 p) empty empty (n0_0_2 p) empty empty empty
theorem n0_0_4_ok (p : Rad) : Node p 0 0 4 (n0_0_4 p) :=
  advance 0 0 4 (by decide)
    (unused rfl) (unused rfl) ((n0_0_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_2_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_5 (p : Rad) : State :=
  recStep p 0 0 5 empty empty (n0_0_4 p) empty empty (n0_0_3 p) empty empty empty
theorem n0_0_5_ok (p : Rad) : Node p 0 0 5 (n0_0_5 p) :=
  advance 0 0 5 (by decide)
    (unused rfl) (unused rfl) ((n0_0_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_3_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_6 (p : Rad) : State :=
  recStep p 0 0 6 empty empty (n0_0_5 p) empty empty (n0_0_4 p) empty empty empty
theorem n0_0_6_ok (p : Rad) : Node p 0 0 6 (n0_0_6 p) :=
  advance 0 0 6 (by decide)
    (unused rfl) (unused rfl) ((n0_0_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_4_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_7 (p : Rad) : State :=
  recStep p 0 0 7 empty empty (n0_0_6 p) empty empty (n0_0_5 p) empty empty empty
theorem n0_0_7_ok (p : Rad) : Node p 0 0 7 (n0_0_7 p) :=
  advance 0 0 7 (by decide)
    (unused rfl) (unused rfl) ((n0_0_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_5_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_8 (p : Rad) : State :=
  recStep p 0 0 8 empty empty (n0_0_7 p) empty empty (n0_0_6 p) empty empty empty
theorem n0_0_8_ok (p : Rad) : Node p 0 0 8 (n0_0_8 p) :=
  advance 0 0 8 (by decide)
    (unused rfl) (unused rfl) ((n0_0_7_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_6_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_9 (p : Rad) : State :=
  recStep p 0 0 9 empty empty (n0_0_8 p) empty empty (n0_0_7 p) empty empty empty
theorem n0_0_9_ok (p : Rad) : Node p 0 0 9 (n0_0_9 p) :=
  advance 0 0 9 (by decide)
    (unused rfl) (unused rfl) ((n0_0_8_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_7_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_10 (p : Rad) : State :=
  recStep p 0 0 10 empty empty (n0_0_9 p) empty empty (n0_0_8 p) empty empty empty
theorem n0_0_10_ok (p : Rad) : Node p 0 0 10 (n0_0_10 p) :=
  advance 0 0 10 (by decide)
    (unused rfl) (unused rfl) ((n0_0_9_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_8_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_11 (p : Rad) : State :=
  recStep p 0 0 11 empty empty (n0_0_10 p) empty empty (n0_0_9 p) empty empty empty
theorem n0_0_11_ok (p : Rad) : Node p 0 0 11 (n0_0_11 p) :=
  advance 0 0 11 (by decide)
    (unused rfl) (unused rfl) ((n0_0_10_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_9_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_12 (p : Rad) : State :=
  recStep p 0 0 12 empty empty (n0_0_11 p) empty empty (n0_0_10 p) empty empty empty
theorem n0_0_12_ok (p : Rad) : Node p 0 0 12 (n0_0_12 p) :=
  advance 0 0 12 (by decide)
    (unused rfl) (unused rfl) ((n0_0_11_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_10_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_13 (p : Rad) : State :=
  recStep p 0 0 13 empty empty (n0_0_12 p) empty empty (n0_0_11 p) empty empty empty
theorem n0_0_13_ok (p : Rad) : Node p 0 0 13 (n0_0_13 p) :=
  advance 0 0 13 (by decide)
    (unused rfl) (unused rfl) ((n0_0_12_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_11_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_0_14 (p : Rad) : State :=
  recStep p 0 0 14 empty empty (n0_0_13 p) empty empty (n0_0_12 p) empty empty empty
theorem n0_0_14_ok (p : Rad) : Node p 0 0 14 (n0_0_14 p) :=
  advance 0 0 14 (by decide)
    (unused rfl) (unused rfl) ((n0_0_13_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_12_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)

def n0_1_0 (p : Rad) : State :=
  recStep p 0 1 0 empty unit empty empty empty empty empty empty empty
theorem n0_1_0_ok (p : Rad) : Node p 0 1 0 (n0_1_0 p) :=
  advance 0 1 0 (by decide)
    (unused rfl) ((start p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_1_1 (p : Rad) : State :=
  recStep p 0 1 1 empty (n0_0_1 p) (n0_1_0 p) empty empty empty empty empty unit
theorem n0_1_1_ok (p : Rad) : Node p 0 1 1 (n0_1_1 p) :=
  advance 0 1 1 (by decide)
    (unused rfl) ((n0_0_1_ok p).input _) ((n0_1_0_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) ((start p).input _)

def n0_1_2 (p : Rad) : State :=
  recStep p 0 1 2 empty (n0_0_2 p) (n0_1_1 p) empty empty (n0_1_0 p) empty empty (n0_0_1 p)
theorem n0_1_2_ok (p : Rad) : Node p 0 1 2 (n0_1_2 p) :=
  advance 0 1 2 (by decide)
    (unused rfl) ((n0_0_2_ok p).input _) ((n0_1_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_1_ok p).input _)

def n0_1_3 (p : Rad) : State :=
  recStep p 0 1 3 empty (n0_0_3 p) (n0_1_2 p) empty empty (n0_1_1 p) empty empty (n0_0_2 p)
theorem n0_1_3_ok (p : Rad) : Node p 0 1 3 (n0_1_3 p) :=
  advance 0 1 3 (by decide)
    (unused rfl) ((n0_0_3_ok p).input _) ((n0_1_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_2_ok p).input _)

def n0_1_4 (p : Rad) : State :=
  recStep p 0 1 4 empty (n0_0_4 p) (n0_1_3 p) empty empty (n0_1_2 p) empty empty (n0_0_3 p)
theorem n0_1_4_ok (p : Rad) : Node p 0 1 4 (n0_1_4 p) :=
  advance 0 1 4 (by decide)
    (unused rfl) ((n0_0_4_ok p).input _) ((n0_1_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_3_ok p).input _)

def n0_1_5 (p : Rad) : State :=
  recStep p 0 1 5 empty (n0_0_5 p) (n0_1_4 p) empty empty (n0_1_3 p) empty empty (n0_0_4 p)
theorem n0_1_5_ok (p : Rad) : Node p 0 1 5 (n0_1_5 p) :=
  advance 0 1 5 (by decide)
    (unused rfl) ((n0_0_5_ok p).input _) ((n0_1_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_4_ok p).input _)

def n0_1_6 (p : Rad) : State :=
  recStep p 0 1 6 empty (n0_0_6 p) (n0_1_5 p) empty empty (n0_1_4 p) empty empty (n0_0_5 p)
theorem n0_1_6_ok (p : Rad) : Node p 0 1 6 (n0_1_6 p) :=
  advance 0 1 6 (by decide)
    (unused rfl) ((n0_0_6_ok p).input _) ((n0_1_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_5_ok p).input _)

def n0_1_7 (p : Rad) : State :=
  recStep p 0 1 7 empty (n0_0_7 p) (n0_1_6 p) empty empty (n0_1_5 p) empty empty (n0_0_6 p)
theorem n0_1_7_ok (p : Rad) : Node p 0 1 7 (n0_1_7 p) :=
  advance 0 1 7 (by decide)
    (unused rfl) ((n0_0_7_ok p).input _) ((n0_1_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_6_ok p).input _)

def n0_1_8 (p : Rad) : State :=
  recStep p 0 1 8 empty (n0_0_8 p) (n0_1_7 p) empty empty (n0_1_6 p) empty empty (n0_0_7 p)
theorem n0_1_8_ok (p : Rad) : Node p 0 1 8 (n0_1_8 p) :=
  advance 0 1 8 (by decide)
    (unused rfl) ((n0_0_8_ok p).input _) ((n0_1_7_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_7_ok p).input _)

def n0_1_9 (p : Rad) : State :=
  recStep p 0 1 9 empty (n0_0_9 p) (n0_1_8 p) empty empty (n0_1_7 p) empty empty (n0_0_8 p)
theorem n0_1_9_ok (p : Rad) : Node p 0 1 9 (n0_1_9 p) :=
  advance 0 1 9 (by decide)
    (unused rfl) ((n0_0_9_ok p).input _) ((n0_1_8_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_7_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_8_ok p).input _)

def n0_1_10 (p : Rad) : State :=
  recStep p 0 1 10 empty (n0_0_10 p) (n0_1_9 p) empty empty (n0_1_8 p) empty empty (n0_0_9 p)
theorem n0_1_10_ok (p : Rad) : Node p 0 1 10 (n0_1_10 p) :=
  advance 0 1 10 (by decide)
    (unused rfl) ((n0_0_10_ok p).input _) ((n0_1_9_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_8_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_9_ok p).input _)

def n0_1_11 (p : Rad) : State :=
  recStep p 0 1 11 empty (n0_0_11 p) (n0_1_10 p) empty empty (n0_1_9 p) empty empty (n0_0_10 p)
theorem n0_1_11_ok (p : Rad) : Node p 0 1 11 (n0_1_11 p) :=
  advance 0 1 11 (by decide)
    (unused rfl) ((n0_0_11_ok p).input _) ((n0_1_10_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_9_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_10_ok p).input _)

def n0_1_12 (p : Rad) : State :=
  recStep p 0 1 12 empty (n0_0_12 p) (n0_1_11 p) empty empty (n0_1_10 p) empty empty (n0_0_11 p)
theorem n0_1_12_ok (p : Rad) : Node p 0 1 12 (n0_1_12 p) :=
  advance 0 1 12 (by decide)
    (unused rfl) ((n0_0_12_ok p).input _) ((n0_1_11_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_10_ok p).input _)
    (unused rfl) (unused rfl) ((n0_0_11_ok p).input _)

def n0_2_0 (p : Rad) : State :=
  recStep p 0 2 0 empty (n0_1_0 p) empty empty unit empty empty empty empty
theorem n0_2_0_ok (p : Rad) : Node p 0 2 0 (n0_2_0 p) :=
  advance 0 2 0 (by decide)
    (unused rfl) ((n0_1_0_ok p).input _) (unused rfl)
    (unused rfl) ((start p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_2_1 (p : Rad) : State :=
  recStep p 0 2 1 empty (n0_1_1 p) (n0_2_0 p) empty (n0_0_1 p) empty empty empty (n0_1_0 p)
theorem n0_2_1_ok (p : Rad) : Node p 0 2 1 (n0_2_1 p) :=
  advance 0 2 1 (by decide)
    (unused rfl) ((n0_1_1_ok p).input _) ((n0_2_0_ok p).input _)
    (unused rfl) ((n0_0_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_1_0_ok p).input _)

def n0_2_2 (p : Rad) : State :=
  recStep p 0 2 2 empty (n0_1_2 p) (n0_2_1 p) empty (n0_0_2 p) (n0_2_0 p) empty empty (n0_1_1 p)
theorem n0_2_2_ok (p : Rad) : Node p 0 2 2 (n0_2_2 p) :=
  advance 0 2 2 (by decide)
    (unused rfl) ((n0_1_2_ok p).input _) ((n0_2_1_ok p).input _)
    (unused rfl) ((n0_0_2_ok p).input _) ((n0_2_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_1_ok p).input _)

def n0_2_3 (p : Rad) : State :=
  recStep p 0 2 3 empty (n0_1_3 p) (n0_2_2 p) empty (n0_0_3 p) (n0_2_1 p) empty empty (n0_1_2 p)
theorem n0_2_3_ok (p : Rad) : Node p 0 2 3 (n0_2_3 p) :=
  advance 0 2 3 (by decide)
    (unused rfl) ((n0_1_3_ok p).input _) ((n0_2_2_ok p).input _)
    (unused rfl) ((n0_0_3_ok p).input _) ((n0_2_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_2_ok p).input _)

def n0_2_4 (p : Rad) : State :=
  recStep p 0 2 4 empty (n0_1_4 p) (n0_2_3 p) empty (n0_0_4 p) (n0_2_2 p) empty empty (n0_1_3 p)
theorem n0_2_4_ok (p : Rad) : Node p 0 2 4 (n0_2_4 p) :=
  advance 0 2 4 (by decide)
    (unused rfl) ((n0_1_4_ok p).input _) ((n0_2_3_ok p).input _)
    (unused rfl) ((n0_0_4_ok p).input _) ((n0_2_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_3_ok p).input _)

def n0_2_5 (p : Rad) : State :=
  recStep p 0 2 5 empty (n0_1_5 p) (n0_2_4 p) empty (n0_0_5 p) (n0_2_3 p) empty empty (n0_1_4 p)
theorem n0_2_5_ok (p : Rad) : Node p 0 2 5 (n0_2_5 p) :=
  advance 0 2 5 (by decide)
    (unused rfl) ((n0_1_5_ok p).input _) ((n0_2_4_ok p).input _)
    (unused rfl) ((n0_0_5_ok p).input _) ((n0_2_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_4_ok p).input _)

def n0_2_6 (p : Rad) : State :=
  recStep p 0 2 6 empty (n0_1_6 p) (n0_2_5 p) empty (n0_0_6 p) (n0_2_4 p) empty empty (n0_1_5 p)
theorem n0_2_6_ok (p : Rad) : Node p 0 2 6 (n0_2_6 p) :=
  advance 0 2 6 (by decide)
    (unused rfl) ((n0_1_6_ok p).input _) ((n0_2_5_ok p).input _)
    (unused rfl) ((n0_0_6_ok p).input _) ((n0_2_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_5_ok p).input _)

def n0_2_7 (p : Rad) : State :=
  recStep p 0 2 7 empty (n0_1_7 p) (n0_2_6 p) empty (n0_0_7 p) (n0_2_5 p) empty empty (n0_1_6 p)
theorem n0_2_7_ok (p : Rad) : Node p 0 2 7 (n0_2_7 p) :=
  advance 0 2 7 (by decide)
    (unused rfl) ((n0_1_7_ok p).input _) ((n0_2_6_ok p).input _)
    (unused rfl) ((n0_0_7_ok p).input _) ((n0_2_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_6_ok p).input _)

def n0_2_8 (p : Rad) : State :=
  recStep p 0 2 8 empty (n0_1_8 p) (n0_2_7 p) empty (n0_0_8 p) (n0_2_6 p) empty empty (n0_1_7 p)
theorem n0_2_8_ok (p : Rad) : Node p 0 2 8 (n0_2_8 p) :=
  advance 0 2 8 (by decide)
    (unused rfl) ((n0_1_8_ok p).input _) ((n0_2_7_ok p).input _)
    (unused rfl) ((n0_0_8_ok p).input _) ((n0_2_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_7_ok p).input _)

def n0_2_9 (p : Rad) : State :=
  recStep p 0 2 9 empty (n0_1_9 p) (n0_2_8 p) empty (n0_0_9 p) (n0_2_7 p) empty empty (n0_1_8 p)
theorem n0_2_9_ok (p : Rad) : Node p 0 2 9 (n0_2_9 p) :=
  advance 0 2 9 (by decide)
    (unused rfl) ((n0_1_9_ok p).input _) ((n0_2_8_ok p).input _)
    (unused rfl) ((n0_0_9_ok p).input _) ((n0_2_7_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_8_ok p).input _)

def n0_2_10 (p : Rad) : State :=
  recStep p 0 2 10 empty (n0_1_10 p) (n0_2_9 p) empty (n0_0_10 p) (n0_2_8 p) empty empty (n0_1_9 p)
theorem n0_2_10_ok (p : Rad) : Node p 0 2 10 (n0_2_10 p) :=
  advance 0 2 10 (by decide)
    (unused rfl) ((n0_1_10_ok p).input _) ((n0_2_9_ok p).input _)
    (unused rfl) ((n0_0_10_ok p).input _) ((n0_2_8_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_9_ok p).input _)

def n0_2_11 (p : Rad) : State :=
  recStep p 0 2 11 empty (n0_1_11 p) (n0_2_10 p) empty (n0_0_11 p) (n0_2_9 p) empty empty (n0_1_10 p)
theorem n0_2_11_ok (p : Rad) : Node p 0 2 11 (n0_2_11 p) :=
  advance 0 2 11 (by decide)
    (unused rfl) ((n0_1_11_ok p).input _) ((n0_2_10_ok p).input _)
    (unused rfl) ((n0_0_11_ok p).input _) ((n0_2_9_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_10_ok p).input _)

def n0_2_12 (p : Rad) : State :=
  recStep p 0 2 12 empty (n0_1_12 p) (n0_2_11 p) empty (n0_0_12 p) (n0_2_10 p) empty empty (n0_1_11 p)
theorem n0_2_12_ok (p : Rad) : Node p 0 2 12 (n0_2_12 p) :=
  advance 0 2 12 (by decide)
    (unused rfl) ((n0_1_12_ok p).input _) ((n0_2_11_ok p).input _)
    (unused rfl) ((n0_0_12_ok p).input _) ((n0_2_10_ok p).input _)
    (unused rfl) (unused rfl) ((n0_1_11_ok p).input _)

def n0_3_0 (p : Rad) : State :=
  recStep p 0 3 0 empty (n0_2_0 p) empty empty (n0_1_0 p) empty empty empty empty
theorem n0_3_0_ok (p : Rad) : Node p 0 3 0 (n0_3_0 p) :=
  advance 0 3 0 (by decide)
    (unused rfl) ((n0_2_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_1_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_3_1 (p : Rad) : State :=
  recStep p 0 3 1 empty (n0_2_1 p) (n0_3_0 p) empty (n0_1_1 p) empty empty empty (n0_2_0 p)
theorem n0_3_1_ok (p : Rad) : Node p 0 3 1 (n0_3_1 p) :=
  advance 0 3 1 (by decide)
    (unused rfl) ((n0_2_1_ok p).input _) ((n0_3_0_ok p).input _)
    (unused rfl) ((n0_1_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_2_0_ok p).input _)

def n0_3_2 (p : Rad) : State :=
  recStep p 0 3 2 empty (n0_2_2 p) (n0_3_1 p) empty (n0_1_2 p) (n0_3_0 p) empty empty (n0_2_1 p)
theorem n0_3_2_ok (p : Rad) : Node p 0 3 2 (n0_3_2 p) :=
  advance 0 3 2 (by decide)
    (unused rfl) ((n0_2_2_ok p).input _) ((n0_3_1_ok p).input _)
    (unused rfl) ((n0_1_2_ok p).input _) ((n0_3_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_1_ok p).input _)

def n0_3_3 (p : Rad) : State :=
  recStep p 0 3 3 empty (n0_2_3 p) (n0_3_2 p) empty (n0_1_3 p) (n0_3_1 p) empty empty (n0_2_2 p)
theorem n0_3_3_ok (p : Rad) : Node p 0 3 3 (n0_3_3 p) :=
  advance 0 3 3 (by decide)
    (unused rfl) ((n0_2_3_ok p).input _) ((n0_3_2_ok p).input _)
    (unused rfl) ((n0_1_3_ok p).input _) ((n0_3_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_2_ok p).input _)

def n0_3_4 (p : Rad) : State :=
  recStep p 0 3 4 empty (n0_2_4 p) (n0_3_3 p) empty (n0_1_4 p) (n0_3_2 p) empty empty (n0_2_3 p)
theorem n0_3_4_ok (p : Rad) : Node p 0 3 4 (n0_3_4 p) :=
  advance 0 3 4 (by decide)
    (unused rfl) ((n0_2_4_ok p).input _) ((n0_3_3_ok p).input _)
    (unused rfl) ((n0_1_4_ok p).input _) ((n0_3_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_3_ok p).input _)

def n0_3_5 (p : Rad) : State :=
  recStep p 0 3 5 empty (n0_2_5 p) (n0_3_4 p) empty (n0_1_5 p) (n0_3_3 p) empty empty (n0_2_4 p)
theorem n0_3_5_ok (p : Rad) : Node p 0 3 5 (n0_3_5 p) :=
  advance 0 3 5 (by decide)
    (unused rfl) ((n0_2_5_ok p).input _) ((n0_3_4_ok p).input _)
    (unused rfl) ((n0_1_5_ok p).input _) ((n0_3_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_4_ok p).input _)

def n0_3_6 (p : Rad) : State :=
  recStep p 0 3 6 empty (n0_2_6 p) (n0_3_5 p) empty (n0_1_6 p) (n0_3_4 p) empty empty (n0_2_5 p)
theorem n0_3_6_ok (p : Rad) : Node p 0 3 6 (n0_3_6 p) :=
  advance 0 3 6 (by decide)
    (unused rfl) ((n0_2_6_ok p).input _) ((n0_3_5_ok p).input _)
    (unused rfl) ((n0_1_6_ok p).input _) ((n0_3_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_5_ok p).input _)

def n0_3_7 (p : Rad) : State :=
  recStep p 0 3 7 empty (n0_2_7 p) (n0_3_6 p) empty (n0_1_7 p) (n0_3_5 p) empty empty (n0_2_6 p)
theorem n0_3_7_ok (p : Rad) : Node p 0 3 7 (n0_3_7 p) :=
  advance 0 3 7 (by decide)
    (unused rfl) ((n0_2_7_ok p).input _) ((n0_3_6_ok p).input _)
    (unused rfl) ((n0_1_7_ok p).input _) ((n0_3_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_6_ok p).input _)

def n0_3_8 (p : Rad) : State :=
  recStep p 0 3 8 empty (n0_2_8 p) (n0_3_7 p) empty (n0_1_8 p) (n0_3_6 p) empty empty (n0_2_7 p)
theorem n0_3_8_ok (p : Rad) : Node p 0 3 8 (n0_3_8 p) :=
  advance 0 3 8 (by decide)
    (unused rfl) ((n0_2_8_ok p).input _) ((n0_3_7_ok p).input _)
    (unused rfl) ((n0_1_8_ok p).input _) ((n0_3_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_7_ok p).input _)

def n0_3_9 (p : Rad) : State :=
  recStep p 0 3 9 empty (n0_2_9 p) (n0_3_8 p) empty (n0_1_9 p) (n0_3_7 p) empty empty (n0_2_8 p)
theorem n0_3_9_ok (p : Rad) : Node p 0 3 9 (n0_3_9 p) :=
  advance 0 3 9 (by decide)
    (unused rfl) ((n0_2_9_ok p).input _) ((n0_3_8_ok p).input _)
    (unused rfl) ((n0_1_9_ok p).input _) ((n0_3_7_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_8_ok p).input _)

def n0_3_10 (p : Rad) : State :=
  recStep p 0 3 10 empty (n0_2_10 p) (n0_3_9 p) empty (n0_1_10 p) (n0_3_8 p) empty empty (n0_2_9 p)
theorem n0_3_10_ok (p : Rad) : Node p 0 3 10 (n0_3_10 p) :=
  advance 0 3 10 (by decide)
    (unused rfl) ((n0_2_10_ok p).input _) ((n0_3_9_ok p).input _)
    (unused rfl) ((n0_1_10_ok p).input _) ((n0_3_8_ok p).input _)
    (unused rfl) (unused rfl) ((n0_2_9_ok p).input _)

def n0_4_0 (p : Rad) : State :=
  recStep p 0 4 0 empty (n0_3_0 p) empty empty (n0_2_0 p) empty empty empty empty
theorem n0_4_0_ok (p : Rad) : Node p 0 4 0 (n0_4_0 p) :=
  advance 0 4 0 (by decide)
    (unused rfl) ((n0_3_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_2_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_4_1 (p : Rad) : State :=
  recStep p 0 4 1 empty (n0_3_1 p) (n0_4_0 p) empty (n0_2_1 p) empty empty empty (n0_3_0 p)
theorem n0_4_1_ok (p : Rad) : Node p 0 4 1 (n0_4_1 p) :=
  advance 0 4 1 (by decide)
    (unused rfl) ((n0_3_1_ok p).input _) ((n0_4_0_ok p).input _)
    (unused rfl) ((n0_2_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_3_0_ok p).input _)

def n0_4_2 (p : Rad) : State :=
  recStep p 0 4 2 empty (n0_3_2 p) (n0_4_1 p) empty (n0_2_2 p) (n0_4_0 p) empty empty (n0_3_1 p)
theorem n0_4_2_ok (p : Rad) : Node p 0 4 2 (n0_4_2 p) :=
  advance 0 4 2 (by decide)
    (unused rfl) ((n0_3_2_ok p).input _) ((n0_4_1_ok p).input _)
    (unused rfl) ((n0_2_2_ok p).input _) ((n0_4_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_1_ok p).input _)

def n0_4_3 (p : Rad) : State :=
  recStep p 0 4 3 empty (n0_3_3 p) (n0_4_2 p) empty (n0_2_3 p) (n0_4_1 p) empty empty (n0_3_2 p)
theorem n0_4_3_ok (p : Rad) : Node p 0 4 3 (n0_4_3 p) :=
  advance 0 4 3 (by decide)
    (unused rfl) ((n0_3_3_ok p).input _) ((n0_4_2_ok p).input _)
    (unused rfl) ((n0_2_3_ok p).input _) ((n0_4_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_2_ok p).input _)

def n0_4_4 (p : Rad) : State :=
  recStep p 0 4 4 empty (n0_3_4 p) (n0_4_3 p) empty (n0_2_4 p) (n0_4_2 p) empty empty (n0_3_3 p)
theorem n0_4_4_ok (p : Rad) : Node p 0 4 4 (n0_4_4 p) :=
  advance 0 4 4 (by decide)
    (unused rfl) ((n0_3_4_ok p).input _) ((n0_4_3_ok p).input _)
    (unused rfl) ((n0_2_4_ok p).input _) ((n0_4_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_3_ok p).input _)

def n0_4_5 (p : Rad) : State :=
  recStep p 0 4 5 empty (n0_3_5 p) (n0_4_4 p) empty (n0_2_5 p) (n0_4_3 p) empty empty (n0_3_4 p)
theorem n0_4_5_ok (p : Rad) : Node p 0 4 5 (n0_4_5 p) :=
  advance 0 4 5 (by decide)
    (unused rfl) ((n0_3_5_ok p).input _) ((n0_4_4_ok p).input _)
    (unused rfl) ((n0_2_5_ok p).input _) ((n0_4_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_4_ok p).input _)

def n0_4_6 (p : Rad) : State :=
  recStep p 0 4 6 empty (n0_3_6 p) (n0_4_5 p) empty (n0_2_6 p) (n0_4_4 p) empty empty (n0_3_5 p)
theorem n0_4_6_ok (p : Rad) : Node p 0 4 6 (n0_4_6 p) :=
  advance 0 4 6 (by decide)
    (unused rfl) ((n0_3_6_ok p).input _) ((n0_4_5_ok p).input _)
    (unused rfl) ((n0_2_6_ok p).input _) ((n0_4_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_5_ok p).input _)

def n0_4_7 (p : Rad) : State :=
  recStep p 0 4 7 empty (n0_3_7 p) (n0_4_6 p) empty (n0_2_7 p) (n0_4_5 p) empty empty (n0_3_6 p)
theorem n0_4_7_ok (p : Rad) : Node p 0 4 7 (n0_4_7 p) :=
  advance 0 4 7 (by decide)
    (unused rfl) ((n0_3_7_ok p).input _) ((n0_4_6_ok p).input _)
    (unused rfl) ((n0_2_7_ok p).input _) ((n0_4_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_6_ok p).input _)

def n0_4_8 (p : Rad) : State :=
  recStep p 0 4 8 empty (n0_3_8 p) (n0_4_7 p) empty (n0_2_8 p) (n0_4_6 p) empty empty (n0_3_7 p)
theorem n0_4_8_ok (p : Rad) : Node p 0 4 8 (n0_4_8 p) :=
  advance 0 4 8 (by decide)
    (unused rfl) ((n0_3_8_ok p).input _) ((n0_4_7_ok p).input _)
    (unused rfl) ((n0_2_8_ok p).input _) ((n0_4_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_7_ok p).input _)

def n0_4_9 (p : Rad) : State :=
  recStep p 0 4 9 empty (n0_3_9 p) (n0_4_8 p) empty (n0_2_9 p) (n0_4_7 p) empty empty (n0_3_8 p)
theorem n0_4_9_ok (p : Rad) : Node p 0 4 9 (n0_4_9 p) :=
  advance 0 4 9 (by decide)
    (unused rfl) ((n0_3_9_ok p).input _) ((n0_4_8_ok p).input _)
    (unused rfl) ((n0_2_9_ok p).input _) ((n0_4_7_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_8_ok p).input _)

def n0_4_10 (p : Rad) : State :=
  recStep p 0 4 10 empty (n0_3_10 p) (n0_4_9 p) empty (n0_2_10 p) (n0_4_8 p) empty empty (n0_3_9 p)
theorem n0_4_10_ok (p : Rad) : Node p 0 4 10 (n0_4_10 p) :=
  advance 0 4 10 (by decide)
    (unused rfl) ((n0_3_10_ok p).input _) ((n0_4_9_ok p).input _)
    (unused rfl) ((n0_2_10_ok p).input _) ((n0_4_8_ok p).input _)
    (unused rfl) (unused rfl) ((n0_3_9_ok p).input _)

def n0_5_0 (p : Rad) : State :=
  recStep p 0 5 0 empty (n0_4_0 p) empty empty (n0_3_0 p) empty empty empty empty
theorem n0_5_0_ok (p : Rad) : Node p 0 5 0 (n0_5_0 p) :=
  advance 0 5 0 (by decide)
    (unused rfl) ((n0_4_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_3_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_5_1 (p : Rad) : State :=
  recStep p 0 5 1 empty (n0_4_1 p) (n0_5_0 p) empty (n0_3_1 p) empty empty empty (n0_4_0 p)
theorem n0_5_1_ok (p : Rad) : Node p 0 5 1 (n0_5_1 p) :=
  advance 0 5 1 (by decide)
    (unused rfl) ((n0_4_1_ok p).input _) ((n0_5_0_ok p).input _)
    (unused rfl) ((n0_3_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_4_0_ok p).input _)

def n0_5_2 (p : Rad) : State :=
  recStep p 0 5 2 empty (n0_4_2 p) (n0_5_1 p) empty (n0_3_2 p) (n0_5_0 p) empty empty (n0_4_1 p)
theorem n0_5_2_ok (p : Rad) : Node p 0 5 2 (n0_5_2 p) :=
  advance 0 5 2 (by decide)
    (unused rfl) ((n0_4_2_ok p).input _) ((n0_5_1_ok p).input _)
    (unused rfl) ((n0_3_2_ok p).input _) ((n0_5_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_4_1_ok p).input _)

def n0_5_3 (p : Rad) : State :=
  recStep p 0 5 3 empty (n0_4_3 p) (n0_5_2 p) empty (n0_3_3 p) (n0_5_1 p) empty empty (n0_4_2 p)
theorem n0_5_3_ok (p : Rad) : Node p 0 5 3 (n0_5_3 p) :=
  advance 0 5 3 (by decide)
    (unused rfl) ((n0_4_3_ok p).input _) ((n0_5_2_ok p).input _)
    (unused rfl) ((n0_3_3_ok p).input _) ((n0_5_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_4_2_ok p).input _)

def n0_5_4 (p : Rad) : State :=
  recStep p 0 5 4 empty (n0_4_4 p) (n0_5_3 p) empty (n0_3_4 p) (n0_5_2 p) empty empty (n0_4_3 p)
theorem n0_5_4_ok (p : Rad) : Node p 0 5 4 (n0_5_4 p) :=
  advance 0 5 4 (by decide)
    (unused rfl) ((n0_4_4_ok p).input _) ((n0_5_3_ok p).input _)
    (unused rfl) ((n0_3_4_ok p).input _) ((n0_5_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_4_3_ok p).input _)

def n0_5_5 (p : Rad) : State :=
  recStep p 0 5 5 empty (n0_4_5 p) (n0_5_4 p) empty (n0_3_5 p) (n0_5_3 p) empty empty (n0_4_4 p)
theorem n0_5_5_ok (p : Rad) : Node p 0 5 5 (n0_5_5 p) :=
  advance 0 5 5 (by decide)
    (unused rfl) ((n0_4_5_ok p).input _) ((n0_5_4_ok p).input _)
    (unused rfl) ((n0_3_5_ok p).input _) ((n0_5_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_4_4_ok p).input _)

def n0_5_6 (p : Rad) : State :=
  recStep p 0 5 6 empty (n0_4_6 p) (n0_5_5 p) empty (n0_3_6 p) (n0_5_4 p) empty empty (n0_4_5 p)
theorem n0_5_6_ok (p : Rad) : Node p 0 5 6 (n0_5_6 p) :=
  advance 0 5 6 (by decide)
    (unused rfl) ((n0_4_6_ok p).input _) ((n0_5_5_ok p).input _)
    (unused rfl) ((n0_3_6_ok p).input _) ((n0_5_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_4_5_ok p).input _)

def n0_5_7 (p : Rad) : State :=
  recStep p 0 5 7 empty (n0_4_7 p) (n0_5_6 p) empty (n0_3_7 p) (n0_5_5 p) empty empty (n0_4_6 p)
theorem n0_5_7_ok (p : Rad) : Node p 0 5 7 (n0_5_7 p) :=
  advance 0 5 7 (by decide)
    (unused rfl) ((n0_4_7_ok p).input _) ((n0_5_6_ok p).input _)
    (unused rfl) ((n0_3_7_ok p).input _) ((n0_5_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_4_6_ok p).input _)

def n0_5_8 (p : Rad) : State :=
  recStep p 0 5 8 empty (n0_4_8 p) (n0_5_7 p) empty (n0_3_8 p) (n0_5_6 p) empty empty (n0_4_7 p)
theorem n0_5_8_ok (p : Rad) : Node p 0 5 8 (n0_5_8 p) :=
  advance 0 5 8 (by decide)
    (unused rfl) ((n0_4_8_ok p).input _) ((n0_5_7_ok p).input _)
    (unused rfl) ((n0_3_8_ok p).input _) ((n0_5_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_4_7_ok p).input _)

def n0_6_0 (p : Rad) : State :=
  recStep p 0 6 0 empty (n0_5_0 p) empty empty (n0_4_0 p) empty empty empty empty
theorem n0_6_0_ok (p : Rad) : Node p 0 6 0 (n0_6_0 p) :=
  advance 0 6 0 (by decide)
    (unused rfl) ((n0_5_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_4_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_6_1 (p : Rad) : State :=
  recStep p 0 6 1 empty (n0_5_1 p) (n0_6_0 p) empty (n0_4_1 p) empty empty empty (n0_5_0 p)
theorem n0_6_1_ok (p : Rad) : Node p 0 6 1 (n0_6_1 p) :=
  advance 0 6 1 (by decide)
    (unused rfl) ((n0_5_1_ok p).input _) ((n0_6_0_ok p).input _)
    (unused rfl) ((n0_4_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_5_0_ok p).input _)

def n0_6_2 (p : Rad) : State :=
  recStep p 0 6 2 empty (n0_5_2 p) (n0_6_1 p) empty (n0_4_2 p) (n0_6_0 p) empty empty (n0_5_1 p)
theorem n0_6_2_ok (p : Rad) : Node p 0 6 2 (n0_6_2 p) :=
  advance 0 6 2 (by decide)
    (unused rfl) ((n0_5_2_ok p).input _) ((n0_6_1_ok p).input _)
    (unused rfl) ((n0_4_2_ok p).input _) ((n0_6_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_5_1_ok p).input _)

def n0_6_3 (p : Rad) : State :=
  recStep p 0 6 3 empty (n0_5_3 p) (n0_6_2 p) empty (n0_4_3 p) (n0_6_1 p) empty empty (n0_5_2 p)
theorem n0_6_3_ok (p : Rad) : Node p 0 6 3 (n0_6_3 p) :=
  advance 0 6 3 (by decide)
    (unused rfl) ((n0_5_3_ok p).input _) ((n0_6_2_ok p).input _)
    (unused rfl) ((n0_4_3_ok p).input _) ((n0_6_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_5_2_ok p).input _)

def n0_6_4 (p : Rad) : State :=
  recStep p 0 6 4 empty (n0_5_4 p) (n0_6_3 p) empty (n0_4_4 p) (n0_6_2 p) empty empty (n0_5_3 p)
theorem n0_6_4_ok (p : Rad) : Node p 0 6 4 (n0_6_4 p) :=
  advance 0 6 4 (by decide)
    (unused rfl) ((n0_5_4_ok p).input _) ((n0_6_3_ok p).input _)
    (unused rfl) ((n0_4_4_ok p).input _) ((n0_6_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_5_3_ok p).input _)

def n0_6_5 (p : Rad) : State :=
  recStep p 0 6 5 empty (n0_5_5 p) (n0_6_4 p) empty (n0_4_5 p) (n0_6_3 p) empty empty (n0_5_4 p)
theorem n0_6_5_ok (p : Rad) : Node p 0 6 5 (n0_6_5 p) :=
  advance 0 6 5 (by decide)
    (unused rfl) ((n0_5_5_ok p).input _) ((n0_6_4_ok p).input _)
    (unused rfl) ((n0_4_5_ok p).input _) ((n0_6_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_5_4_ok p).input _)

def n0_6_6 (p : Rad) : State :=
  recStep p 0 6 6 empty (n0_5_6 p) (n0_6_5 p) empty (n0_4_6 p) (n0_6_4 p) empty empty (n0_5_5 p)
theorem n0_6_6_ok (p : Rad) : Node p 0 6 6 (n0_6_6 p) :=
  advance 0 6 6 (by decide)
    (unused rfl) ((n0_5_6_ok p).input _) ((n0_6_5_ok p).input _)
    (unused rfl) ((n0_4_6_ok p).input _) ((n0_6_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_5_5_ok p).input _)

def n0_6_7 (p : Rad) : State :=
  recStep p 0 6 7 empty (n0_5_7 p) (n0_6_6 p) empty (n0_4_7 p) (n0_6_5 p) empty empty (n0_5_6 p)
theorem n0_6_7_ok (p : Rad) : Node p 0 6 7 (n0_6_7 p) :=
  advance 0 6 7 (by decide)
    (unused rfl) ((n0_5_7_ok p).input _) ((n0_6_6_ok p).input _)
    (unused rfl) ((n0_4_7_ok p).input _) ((n0_6_5_ok p).input _)
    (unused rfl) (unused rfl) ((n0_5_6_ok p).input _)

def n0_6_8 (p : Rad) : State :=
  recStep p 0 6 8 empty (n0_5_8 p) (n0_6_7 p) empty (n0_4_8 p) (n0_6_6 p) empty empty (n0_5_7 p)
theorem n0_6_8_ok (p : Rad) : Node p 0 6 8 (n0_6_8 p) :=
  advance 0 6 8 (by decide)
    (unused rfl) ((n0_5_8_ok p).input _) ((n0_6_7_ok p).input _)
    (unused rfl) ((n0_4_8_ok p).input _) ((n0_6_6_ok p).input _)
    (unused rfl) (unused rfl) ((n0_5_7_ok p).input _)

def n0_7_0 (p : Rad) : State :=
  recStep p 0 7 0 empty (n0_6_0 p) empty empty (n0_5_0 p) empty empty empty empty
theorem n0_7_0_ok (p : Rad) : Node p 0 7 0 (n0_7_0 p) :=
  advance 0 7 0 (by decide)
    (unused rfl) ((n0_6_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_5_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_7_1 (p : Rad) : State :=
  recStep p 0 7 1 empty (n0_6_1 p) (n0_7_0 p) empty (n0_5_1 p) empty empty empty (n0_6_0 p)
theorem n0_7_1_ok (p : Rad) : Node p 0 7 1 (n0_7_1 p) :=
  advance 0 7 1 (by decide)
    (unused rfl) ((n0_6_1_ok p).input _) ((n0_7_0_ok p).input _)
    (unused rfl) ((n0_5_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_6_0_ok p).input _)

def n0_7_2 (p : Rad) : State :=
  recStep p 0 7 2 empty (n0_6_2 p) (n0_7_1 p) empty (n0_5_2 p) (n0_7_0 p) empty empty (n0_6_1 p)
theorem n0_7_2_ok (p : Rad) : Node p 0 7 2 (n0_7_2 p) :=
  advance 0 7 2 (by decide)
    (unused rfl) ((n0_6_2_ok p).input _) ((n0_7_1_ok p).input _)
    (unused rfl) ((n0_5_2_ok p).input _) ((n0_7_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_6_1_ok p).input _)

def n0_7_3 (p : Rad) : State :=
  recStep p 0 7 3 empty (n0_6_3 p) (n0_7_2 p) empty (n0_5_3 p) (n0_7_1 p) empty empty (n0_6_2 p)
theorem n0_7_3_ok (p : Rad) : Node p 0 7 3 (n0_7_3 p) :=
  advance 0 7 3 (by decide)
    (unused rfl) ((n0_6_3_ok p).input _) ((n0_7_2_ok p).input _)
    (unused rfl) ((n0_5_3_ok p).input _) ((n0_7_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_6_2_ok p).input _)

def n0_7_4 (p : Rad) : State :=
  recStep p 0 7 4 empty (n0_6_4 p) (n0_7_3 p) empty (n0_5_4 p) (n0_7_2 p) empty empty (n0_6_3 p)
theorem n0_7_4_ok (p : Rad) : Node p 0 7 4 (n0_7_4 p) :=
  advance 0 7 4 (by decide)
    (unused rfl) ((n0_6_4_ok p).input _) ((n0_7_3_ok p).input _)
    (unused rfl) ((n0_5_4_ok p).input _) ((n0_7_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_6_3_ok p).input _)

def n0_7_5 (p : Rad) : State :=
  recStep p 0 7 5 empty (n0_6_5 p) (n0_7_4 p) empty (n0_5_5 p) (n0_7_3 p) empty empty (n0_6_4 p)
theorem n0_7_5_ok (p : Rad) : Node p 0 7 5 (n0_7_5 p) :=
  advance 0 7 5 (by decide)
    (unused rfl) ((n0_6_5_ok p).input _) ((n0_7_4_ok p).input _)
    (unused rfl) ((n0_5_5_ok p).input _) ((n0_7_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_6_4_ok p).input _)

def n0_7_6 (p : Rad) : State :=
  recStep p 0 7 6 empty (n0_6_6 p) (n0_7_5 p) empty (n0_5_6 p) (n0_7_4 p) empty empty (n0_6_5 p)
theorem n0_7_6_ok (p : Rad) : Node p 0 7 6 (n0_7_6 p) :=
  advance 0 7 6 (by decide)
    (unused rfl) ((n0_6_6_ok p).input _) ((n0_7_5_ok p).input _)
    (unused rfl) ((n0_5_6_ok p).input _) ((n0_7_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_6_5_ok p).input _)

def n0_8_0 (p : Rad) : State :=
  recStep p 0 8 0 empty (n0_7_0 p) empty empty (n0_6_0 p) empty empty empty empty
theorem n0_8_0_ok (p : Rad) : Node p 0 8 0 (n0_8_0 p) :=
  advance 0 8 0 (by decide)
    (unused rfl) ((n0_7_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_6_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_8_1 (p : Rad) : State :=
  recStep p 0 8 1 empty (n0_7_1 p) (n0_8_0 p) empty (n0_6_1 p) empty empty empty (n0_7_0 p)
theorem n0_8_1_ok (p : Rad) : Node p 0 8 1 (n0_8_1 p) :=
  advance 0 8 1 (by decide)
    (unused rfl) ((n0_7_1_ok p).input _) ((n0_8_0_ok p).input _)
    (unused rfl) ((n0_6_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_7_0_ok p).input _)

def n0_8_2 (p : Rad) : State :=
  recStep p 0 8 2 empty (n0_7_2 p) (n0_8_1 p) empty (n0_6_2 p) (n0_8_0 p) empty empty (n0_7_1 p)
theorem n0_8_2_ok (p : Rad) : Node p 0 8 2 (n0_8_2 p) :=
  advance 0 8 2 (by decide)
    (unused rfl) ((n0_7_2_ok p).input _) ((n0_8_1_ok p).input _)
    (unused rfl) ((n0_6_2_ok p).input _) ((n0_8_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_7_1_ok p).input _)

def n0_8_3 (p : Rad) : State :=
  recStep p 0 8 3 empty (n0_7_3 p) (n0_8_2 p) empty (n0_6_3 p) (n0_8_1 p) empty empty (n0_7_2 p)
theorem n0_8_3_ok (p : Rad) : Node p 0 8 3 (n0_8_3 p) :=
  advance 0 8 3 (by decide)
    (unused rfl) ((n0_7_3_ok p).input _) ((n0_8_2_ok p).input _)
    (unused rfl) ((n0_6_3_ok p).input _) ((n0_8_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_7_2_ok p).input _)

def n0_8_4 (p : Rad) : State :=
  recStep p 0 8 4 empty (n0_7_4 p) (n0_8_3 p) empty (n0_6_4 p) (n0_8_2 p) empty empty (n0_7_3 p)
theorem n0_8_4_ok (p : Rad) : Node p 0 8 4 (n0_8_4 p) :=
  advance 0 8 4 (by decide)
    (unused rfl) ((n0_7_4_ok p).input _) ((n0_8_3_ok p).input _)
    (unused rfl) ((n0_6_4_ok p).input _) ((n0_8_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_7_3_ok p).input _)

def n0_8_5 (p : Rad) : State :=
  recStep p 0 8 5 empty (n0_7_5 p) (n0_8_4 p) empty (n0_6_5 p) (n0_8_3 p) empty empty (n0_7_4 p)
theorem n0_8_5_ok (p : Rad) : Node p 0 8 5 (n0_8_5 p) :=
  advance 0 8 5 (by decide)
    (unused rfl) ((n0_7_5_ok p).input _) ((n0_8_4_ok p).input _)
    (unused rfl) ((n0_6_5_ok p).input _) ((n0_8_3_ok p).input _)
    (unused rfl) (unused rfl) ((n0_7_4_ok p).input _)

def n0_8_6 (p : Rad) : State :=
  recStep p 0 8 6 empty (n0_7_6 p) (n0_8_5 p) empty (n0_6_6 p) (n0_8_4 p) empty empty (n0_7_5 p)
theorem n0_8_6_ok (p : Rad) : Node p 0 8 6 (n0_8_6 p) :=
  advance 0 8 6 (by decide)
    (unused rfl) ((n0_7_6_ok p).input _) ((n0_8_5_ok p).input _)
    (unused rfl) ((n0_6_6_ok p).input _) ((n0_8_4_ok p).input _)
    (unused rfl) (unused rfl) ((n0_7_5_ok p).input _)

def n0_9_0 (p : Rad) : State :=
  recStep p 0 9 0 empty (n0_8_0 p) empty empty (n0_7_0 p) empty empty empty empty
theorem n0_9_0_ok (p : Rad) : Node p 0 9 0 (n0_9_0 p) :=
  advance 0 9 0 (by decide)
    (unused rfl) ((n0_8_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_7_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_9_1 (p : Rad) : State :=
  recStep p 0 9 1 empty (n0_8_1 p) (n0_9_0 p) empty (n0_7_1 p) empty empty empty (n0_8_0 p)
theorem n0_9_1_ok (p : Rad) : Node p 0 9 1 (n0_9_1 p) :=
  advance 0 9 1 (by decide)
    (unused rfl) ((n0_8_1_ok p).input _) ((n0_9_0_ok p).input _)
    (unused rfl) ((n0_7_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_8_0_ok p).input _)

def n0_9_2 (p : Rad) : State :=
  recStep p 0 9 2 empty (n0_8_2 p) (n0_9_1 p) empty (n0_7_2 p) (n0_9_0 p) empty empty (n0_8_1 p)
theorem n0_9_2_ok (p : Rad) : Node p 0 9 2 (n0_9_2 p) :=
  advance 0 9 2 (by decide)
    (unused rfl) ((n0_8_2_ok p).input _) ((n0_9_1_ok p).input _)
    (unused rfl) ((n0_7_2_ok p).input _) ((n0_9_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_8_1_ok p).input _)

def n0_9_3 (p : Rad) : State :=
  recStep p 0 9 3 empty (n0_8_3 p) (n0_9_2 p) empty (n0_7_3 p) (n0_9_1 p) empty empty (n0_8_2 p)
theorem n0_9_3_ok (p : Rad) : Node p 0 9 3 (n0_9_3 p) :=
  advance 0 9 3 (by decide)
    (unused rfl) ((n0_8_3_ok p).input _) ((n0_9_2_ok p).input _)
    (unused rfl) ((n0_7_3_ok p).input _) ((n0_9_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_8_2_ok p).input _)

def n0_9_4 (p : Rad) : State :=
  recStep p 0 9 4 empty (n0_8_4 p) (n0_9_3 p) empty (n0_7_4 p) (n0_9_2 p) empty empty (n0_8_3 p)
theorem n0_9_4_ok (p : Rad) : Node p 0 9 4 (n0_9_4 p) :=
  advance 0 9 4 (by decide)
    (unused rfl) ((n0_8_4_ok p).input _) ((n0_9_3_ok p).input _)
    (unused rfl) ((n0_7_4_ok p).input _) ((n0_9_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_8_3_ok p).input _)

def n0_10_0 (p : Rad) : State :=
  recStep p 0 10 0 empty (n0_9_0 p) empty empty (n0_8_0 p) empty empty empty empty
theorem n0_10_0_ok (p : Rad) : Node p 0 10 0 (n0_10_0 p) :=
  advance 0 10 0 (by decide)
    (unused rfl) ((n0_9_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_8_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_10_1 (p : Rad) : State :=
  recStep p 0 10 1 empty (n0_9_1 p) (n0_10_0 p) empty (n0_8_1 p) empty empty empty (n0_9_0 p)
theorem n0_10_1_ok (p : Rad) : Node p 0 10 1 (n0_10_1 p) :=
  advance 0 10 1 (by decide)
    (unused rfl) ((n0_9_1_ok p).input _) ((n0_10_0_ok p).input _)
    (unused rfl) ((n0_8_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_9_0_ok p).input _)

def n0_10_2 (p : Rad) : State :=
  recStep p 0 10 2 empty (n0_9_2 p) (n0_10_1 p) empty (n0_8_2 p) (n0_10_0 p) empty empty (n0_9_1 p)
theorem n0_10_2_ok (p : Rad) : Node p 0 10 2 (n0_10_2 p) :=
  advance 0 10 2 (by decide)
    (unused rfl) ((n0_9_2_ok p).input _) ((n0_10_1_ok p).input _)
    (unused rfl) ((n0_8_2_ok p).input _) ((n0_10_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_9_1_ok p).input _)

def n0_10_3 (p : Rad) : State :=
  recStep p 0 10 3 empty (n0_9_3 p) (n0_10_2 p) empty (n0_8_3 p) (n0_10_1 p) empty empty (n0_9_2 p)
theorem n0_10_3_ok (p : Rad) : Node p 0 10 3 (n0_10_3 p) :=
  advance 0 10 3 (by decide)
    (unused rfl) ((n0_9_3_ok p).input _) ((n0_10_2_ok p).input _)
    (unused rfl) ((n0_8_3_ok p).input _) ((n0_10_1_ok p).input _)
    (unused rfl) (unused rfl) ((n0_9_2_ok p).input _)

def n0_10_4 (p : Rad) : State :=
  recStep p 0 10 4 empty (n0_9_4 p) (n0_10_3 p) empty (n0_8_4 p) (n0_10_2 p) empty empty (n0_9_3 p)
theorem n0_10_4_ok (p : Rad) : Node p 0 10 4 (n0_10_4 p) :=
  advance 0 10 4 (by decide)
    (unused rfl) ((n0_9_4_ok p).input _) ((n0_10_3_ok p).input _)
    (unused rfl) ((n0_8_4_ok p).input _) ((n0_10_2_ok p).input _)
    (unused rfl) (unused rfl) ((n0_9_3_ok p).input _)

def n0_11_0 (p : Rad) : State :=
  recStep p 0 11 0 empty (n0_10_0 p) empty empty (n0_9_0 p) empty empty empty empty
theorem n0_11_0_ok (p : Rad) : Node p 0 11 0 (n0_11_0 p) :=
  advance 0 11 0 (by decide)
    (unused rfl) ((n0_10_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_9_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_11_1 (p : Rad) : State :=
  recStep p 0 11 1 empty (n0_10_1 p) (n0_11_0 p) empty (n0_9_1 p) empty empty empty (n0_10_0 p)
theorem n0_11_1_ok (p : Rad) : Node p 0 11 1 (n0_11_1 p) :=
  advance 0 11 1 (by decide)
    (unused rfl) ((n0_10_1_ok p).input _) ((n0_11_0_ok p).input _)
    (unused rfl) ((n0_9_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_10_0_ok p).input _)

def n0_11_2 (p : Rad) : State :=
  recStep p 0 11 2 empty (n0_10_2 p) (n0_11_1 p) empty (n0_9_2 p) (n0_11_0 p) empty empty (n0_10_1 p)
theorem n0_11_2_ok (p : Rad) : Node p 0 11 2 (n0_11_2 p) :=
  advance 0 11 2 (by decide)
    (unused rfl) ((n0_10_2_ok p).input _) ((n0_11_1_ok p).input _)
    (unused rfl) ((n0_9_2_ok p).input _) ((n0_11_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_10_1_ok p).input _)

def n0_12_0 (p : Rad) : State :=
  recStep p 0 12 0 empty (n0_11_0 p) empty empty (n0_10_0 p) empty empty empty empty
theorem n0_12_0_ok (p : Rad) : Node p 0 12 0 (n0_12_0 p) :=
  advance 0 12 0 (by decide)
    (unused rfl) ((n0_11_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_10_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_12_1 (p : Rad) : State :=
  recStep p 0 12 1 empty (n0_11_1 p) (n0_12_0 p) empty (n0_10_1 p) empty empty empty (n0_11_0 p)
theorem n0_12_1_ok (p : Rad) : Node p 0 12 1 (n0_12_1 p) :=
  advance 0 12 1 (by decide)
    (unused rfl) ((n0_11_1_ok p).input _) ((n0_12_0_ok p).input _)
    (unused rfl) ((n0_10_1_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) ((n0_11_0_ok p).input _)

def n0_12_2 (p : Rad) : State :=
  recStep p 0 12 2 empty (n0_11_2 p) (n0_12_1 p) empty (n0_10_2 p) (n0_12_0 p) empty empty (n0_11_1 p)
theorem n0_12_2_ok (p : Rad) : Node p 0 12 2 (n0_12_2 p) :=
  advance 0 12 2 (by decide)
    (unused rfl) ((n0_11_2_ok p).input _) ((n0_12_1_ok p).input _)
    (unused rfl) ((n0_10_2_ok p).input _) ((n0_12_0_ok p).input _)
    (unused rfl) (unused rfl) ((n0_11_1_ok p).input _)

def n0_13_0 (p : Rad) : State :=
  recStep p 0 13 0 empty (n0_12_0 p) empty empty (n0_11_0 p) empty empty empty empty
theorem n0_13_0_ok (p : Rad) : Node p 0 13 0 (n0_13_0 p) :=
  advance 0 13 0 (by decide)
    (unused rfl) ((n0_12_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_11_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n0_14_0 (p : Rad) : State :=
  recStep p 0 14 0 empty (n0_13_0 p) empty empty (n0_12_0 p) empty empty empty empty
theorem n0_14_0_ok (p : Rad) : Node p 0 14 0 (n0_14_0 p) :=
  advance 0 14 0 (by decide)
    (unused rfl) ((n0_13_0_ok p).input _) (unused rfl)
    (unused rfl) ((n0_12_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n1_0_0 (p : Rad) : State :=
  recStep p 1 0 0 unit empty empty empty empty empty empty empty empty
theorem n1_0_0_ok (p : Rad) : Node p 1 0 0 (n1_0_0 p) :=
  advance 1 0 0 (by decide)
    ((start p).input _) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n1_0_1 (p : Rad) : State :=
  recStep p 1 0 1 (n0_0_1 p) empty (n1_0_0 p) empty empty empty empty unit empty
theorem n1_0_1_ok (p : Rad) : Node p 1 0 1 (n1_0_1 p) :=
  advance 1 0 1 (by decide)
    ((n0_0_1_ok p).input _) (unused rfl) ((n1_0_0_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)
    (unused rfl) ((start p).input _) (unused rfl)

def n1_0_2 (p : Rad) : State :=
  recStep p 1 0 2 (n0_0_2 p) empty (n1_0_1 p) empty empty (n1_0_0 p) empty (n0_0_1 p) empty
theorem n1_0_2_ok (p : Rad) : Node p 1 0 2 (n1_0_2 p) :=
  advance 1 0 2 (by decide)
    ((n0_0_2_ok p).input _) (unused rfl) ((n1_0_1_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_0_ok p).input _)
    (unused rfl) ((n0_0_1_ok p).input _) (unused rfl)

def n1_0_3 (p : Rad) : State :=
  recStep p 1 0 3 (n0_0_3 p) empty (n1_0_2 p) empty empty (n1_0_1 p) empty (n0_0_2 p) empty
theorem n1_0_3_ok (p : Rad) : Node p 1 0 3 (n1_0_3 p) :=
  advance 1 0 3 (by decide)
    ((n0_0_3_ok p).input _) (unused rfl) ((n1_0_2_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_1_ok p).input _)
    (unused rfl) ((n0_0_2_ok p).input _) (unused rfl)

def n1_0_4 (p : Rad) : State :=
  recStep p 1 0 4 (n0_0_4 p) empty (n1_0_3 p) empty empty (n1_0_2 p) empty (n0_0_3 p) empty
theorem n1_0_4_ok (p : Rad) : Node p 1 0 4 (n1_0_4 p) :=
  advance 1 0 4 (by decide)
    ((n0_0_4_ok p).input _) (unused rfl) ((n1_0_3_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_2_ok p).input _)
    (unused rfl) ((n0_0_3_ok p).input _) (unused rfl)

def n1_0_5 (p : Rad) : State :=
  recStep p 1 0 5 (n0_0_5 p) empty (n1_0_4 p) empty empty (n1_0_3 p) empty (n0_0_4 p) empty
theorem n1_0_5_ok (p : Rad) : Node p 1 0 5 (n1_0_5 p) :=
  advance 1 0 5 (by decide)
    ((n0_0_5_ok p).input _) (unused rfl) ((n1_0_4_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_3_ok p).input _)
    (unused rfl) ((n0_0_4_ok p).input _) (unused rfl)

def n1_0_6 (p : Rad) : State :=
  recStep p 1 0 6 (n0_0_6 p) empty (n1_0_5 p) empty empty (n1_0_4 p) empty (n0_0_5 p) empty
theorem n1_0_6_ok (p : Rad) : Node p 1 0 6 (n1_0_6 p) :=
  advance 1 0 6 (by decide)
    ((n0_0_6_ok p).input _) (unused rfl) ((n1_0_5_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_4_ok p).input _)
    (unused rfl) ((n0_0_5_ok p).input _) (unused rfl)

def n1_0_7 (p : Rad) : State :=
  recStep p 1 0 7 (n0_0_7 p) empty (n1_0_6 p) empty empty (n1_0_5 p) empty (n0_0_6 p) empty
theorem n1_0_7_ok (p : Rad) : Node p 1 0 7 (n1_0_7 p) :=
  advance 1 0 7 (by decide)
    ((n0_0_7_ok p).input _) (unused rfl) ((n1_0_6_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_5_ok p).input _)
    (unused rfl) ((n0_0_6_ok p).input _) (unused rfl)

def n1_0_8 (p : Rad) : State :=
  recStep p 1 0 8 (n0_0_8 p) empty (n1_0_7 p) empty empty (n1_0_6 p) empty (n0_0_7 p) empty
theorem n1_0_8_ok (p : Rad) : Node p 1 0 8 (n1_0_8 p) :=
  advance 1 0 8 (by decide)
    ((n0_0_8_ok p).input _) (unused rfl) ((n1_0_7_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_6_ok p).input _)
    (unused rfl) ((n0_0_7_ok p).input _) (unused rfl)

def n1_0_9 (p : Rad) : State :=
  recStep p 1 0 9 (n0_0_9 p) empty (n1_0_8 p) empty empty (n1_0_7 p) empty (n0_0_8 p) empty
theorem n1_0_9_ok (p : Rad) : Node p 1 0 9 (n1_0_9 p) :=
  advance 1 0 9 (by decide)
    ((n0_0_9_ok p).input _) (unused rfl) ((n1_0_8_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_7_ok p).input _)
    (unused rfl) ((n0_0_8_ok p).input _) (unused rfl)

def n1_0_10 (p : Rad) : State :=
  recStep p 1 0 10 (n0_0_10 p) empty (n1_0_9 p) empty empty (n1_0_8 p) empty (n0_0_9 p) empty
theorem n1_0_10_ok (p : Rad) : Node p 1 0 10 (n1_0_10 p) :=
  advance 1 0 10 (by decide)
    ((n0_0_10_ok p).input _) (unused rfl) ((n1_0_9_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_8_ok p).input _)
    (unused rfl) ((n0_0_9_ok p).input _) (unused rfl)

def n1_0_11 (p : Rad) : State :=
  recStep p 1 0 11 (n0_0_11 p) empty (n1_0_10 p) empty empty (n1_0_9 p) empty (n0_0_10 p) empty
theorem n1_0_11_ok (p : Rad) : Node p 1 0 11 (n1_0_11 p) :=
  advance 1 0 11 (by decide)
    ((n0_0_11_ok p).input _) (unused rfl) ((n1_0_10_ok p).input _)
    (unused rfl) (unused rfl) ((n1_0_9_ok p).input _)
    (unused rfl) ((n0_0_10_ok p).input _) (unused rfl)

def n1_1_0 (p : Rad) : State :=
  recStep p 1 1 0 (n0_1_0 p) (n1_0_0 p) empty empty empty empty unit empty empty
theorem n1_1_0_ok (p : Rad) : Node p 1 1 0 (n1_1_0 p) :=
  advance 1 1 0 (by decide)
    ((n0_1_0_ok p).input _) ((n1_0_0_ok p).input _) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)
    ((start p).input _) (unused rfl) (unused rfl)

def n1_1_1 (p : Rad) : State :=
  recStep p 1 1 1 (n0_1_1 p) (n1_0_1 p) (n1_1_0 p) empty empty empty (n0_0_1 p) (n0_1_0 p) (n1_0_0 p)
theorem n1_1_1_ok (p : Rad) : Node p 1 1 1 (n1_1_1 p) :=
  advance 1 1 1 (by decide)
    ((n0_1_1_ok p).input _) ((n1_0_1_ok p).input _) ((n1_1_0_ok p).input _)
    (unused rfl) (unused rfl) (unused rfl)
    ((n0_0_1_ok p).input _) ((n0_1_0_ok p).input _) ((n1_0_0_ok p).input _)

def n1_1_2 (p : Rad) : State :=
  recStep p 1 1 2 (n0_1_2 p) (n1_0_2 p) (n1_1_1 p) empty empty (n1_1_0 p) (n0_0_2 p) (n0_1_1 p) (n1_0_1 p)
theorem n1_1_2_ok (p : Rad) : Node p 1 1 2 (n1_1_2 p) :=
  advance 1 1 2 (by decide)
    ((n0_1_2_ok p).input _) ((n1_0_2_ok p).input _) ((n1_1_1_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_0_ok p).input _)
    ((n0_0_2_ok p).input _) ((n0_1_1_ok p).input _) ((n1_0_1_ok p).input _)

def n1_1_3 (p : Rad) : State :=
  recStep p 1 1 3 (n0_1_3 p) (n1_0_3 p) (n1_1_2 p) empty empty (n1_1_1 p) (n0_0_3 p) (n0_1_2 p) (n1_0_2 p)
theorem n1_1_3_ok (p : Rad) : Node p 1 1 3 (n1_1_3 p) :=
  advance 1 1 3 (by decide)
    ((n0_1_3_ok p).input _) ((n1_0_3_ok p).input _) ((n1_1_2_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_1_ok p).input _)
    ((n0_0_3_ok p).input _) ((n0_1_2_ok p).input _) ((n1_0_2_ok p).input _)

def n1_1_4 (p : Rad) : State :=
  recStep p 1 1 4 (n0_1_4 p) (n1_0_4 p) (n1_1_3 p) empty empty (n1_1_2 p) (n0_0_4 p) (n0_1_3 p) (n1_0_3 p)
theorem n1_1_4_ok (p : Rad) : Node p 1 1 4 (n1_1_4 p) :=
  advance 1 1 4 (by decide)
    ((n0_1_4_ok p).input _) ((n1_0_4_ok p).input _) ((n1_1_3_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_2_ok p).input _)
    ((n0_0_4_ok p).input _) ((n0_1_3_ok p).input _) ((n1_0_3_ok p).input _)

def n1_1_5 (p : Rad) : State :=
  recStep p 1 1 5 (n0_1_5 p) (n1_0_5 p) (n1_1_4 p) empty empty (n1_1_3 p) (n0_0_5 p) (n0_1_4 p) (n1_0_4 p)
theorem n1_1_5_ok (p : Rad) : Node p 1 1 5 (n1_1_5 p) :=
  advance 1 1 5 (by decide)
    ((n0_1_5_ok p).input _) ((n1_0_5_ok p).input _) ((n1_1_4_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_3_ok p).input _)
    ((n0_0_5_ok p).input _) ((n0_1_4_ok p).input _) ((n1_0_4_ok p).input _)

def n1_1_6 (p : Rad) : State :=
  recStep p 1 1 6 (n0_1_6 p) (n1_0_6 p) (n1_1_5 p) empty empty (n1_1_4 p) (n0_0_6 p) (n0_1_5 p) (n1_0_5 p)
theorem n1_1_6_ok (p : Rad) : Node p 1 1 6 (n1_1_6 p) :=
  advance 1 1 6 (by decide)
    ((n0_1_6_ok p).input _) ((n1_0_6_ok p).input _) ((n1_1_5_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_4_ok p).input _)
    ((n0_0_6_ok p).input _) ((n0_1_5_ok p).input _) ((n1_0_5_ok p).input _)

def n1_1_7 (p : Rad) : State :=
  recStep p 1 1 7 (n0_1_7 p) (n1_0_7 p) (n1_1_6 p) empty empty (n1_1_5 p) (n0_0_7 p) (n0_1_6 p) (n1_0_6 p)
theorem n1_1_7_ok (p : Rad) : Node p 1 1 7 (n1_1_7 p) :=
  advance 1 1 7 (by decide)
    ((n0_1_7_ok p).input _) ((n1_0_7_ok p).input _) ((n1_1_6_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_5_ok p).input _)
    ((n0_0_7_ok p).input _) ((n0_1_6_ok p).input _) ((n1_0_6_ok p).input _)

def n1_1_8 (p : Rad) : State :=
  recStep p 1 1 8 (n0_1_8 p) (n1_0_8 p) (n1_1_7 p) empty empty (n1_1_6 p) (n0_0_8 p) (n0_1_7 p) (n1_0_7 p)
theorem n1_1_8_ok (p : Rad) : Node p 1 1 8 (n1_1_8 p) :=
  advance 1 1 8 (by decide)
    ((n0_1_8_ok p).input _) ((n1_0_8_ok p).input _) ((n1_1_7_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_6_ok p).input _)
    ((n0_0_8_ok p).input _) ((n0_1_7_ok p).input _) ((n1_0_7_ok p).input _)

def n1_1_9 (p : Rad) : State :=
  recStep p 1 1 9 (n0_1_9 p) (n1_0_9 p) (n1_1_8 p) empty empty (n1_1_7 p) (n0_0_9 p) (n0_1_8 p) (n1_0_8 p)
theorem n1_1_9_ok (p : Rad) : Node p 1 1 9 (n1_1_9 p) :=
  advance 1 1 9 (by decide)
    ((n0_1_9_ok p).input _) ((n1_0_9_ok p).input _) ((n1_1_8_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_7_ok p).input _)
    ((n0_0_9_ok p).input _) ((n0_1_8_ok p).input _) ((n1_0_8_ok p).input _)

def n1_1_10 (p : Rad) : State :=
  recStep p 1 1 10 (n0_1_10 p) (n1_0_10 p) (n1_1_9 p) empty empty (n1_1_8 p) (n0_0_10 p) (n0_1_9 p) (n1_0_9 p)
theorem n1_1_10_ok (p : Rad) : Node p 1 1 10 (n1_1_10 p) :=
  advance 1 1 10 (by decide)
    ((n0_1_10_ok p).input _) ((n1_0_10_ok p).input _) ((n1_1_9_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_8_ok p).input _)
    ((n0_0_10_ok p).input _) ((n0_1_9_ok p).input _) ((n1_0_9_ok p).input _)

def n1_1_11 (p : Rad) : State :=
  recStep p 1 1 11 (n0_1_11 p) (n1_0_11 p) (n1_1_10 p) empty empty (n1_1_9 p) (n0_0_11 p) (n0_1_10 p) (n1_0_10 p)
theorem n1_1_11_ok (p : Rad) : Node p 1 1 11 (n1_1_11 p) :=
  advance 1 1 11 (by decide)
    ((n0_1_11_ok p).input _) ((n1_0_11_ok p).input _) ((n1_1_10_ok p).input _)
    (unused rfl) (unused rfl) ((n1_1_9_ok p).input _)
    ((n0_0_11_ok p).input _) ((n0_1_10_ok p).input _) ((n1_0_10_ok p).input _)

def n1_2_0 (p : Rad) : State :=
  recStep p 1 2 0 (n0_2_0 p) (n1_1_0 p) empty empty (n1_0_0 p) empty (n0_1_0 p) empty empty
theorem n1_2_0_ok (p : Rad) : Node p 1 2 0 (n1_2_0 p) :=
  advance 1 2 0 (by decide)
    ((n0_2_0_ok p).input _) ((n1_1_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_0_0_ok p).input _) (unused rfl)
    ((n0_1_0_ok p).input _) (unused rfl) (unused rfl)

def n1_2_1 (p : Rad) : State :=
  recStep p 1 2 1 (n0_2_1 p) (n1_1_1 p) (n1_2_0 p) empty (n1_0_1 p) empty (n0_1_1 p) (n0_2_0 p) (n1_1_0 p)
theorem n1_2_1_ok (p : Rad) : Node p 1 2 1 (n1_2_1 p) :=
  advance 1 2 1 (by decide)
    ((n0_2_1_ok p).input _) ((n1_1_1_ok p).input _) ((n1_2_0_ok p).input _)
    (unused rfl) ((n1_0_1_ok p).input _) (unused rfl)
    ((n0_1_1_ok p).input _) ((n0_2_0_ok p).input _) ((n1_1_0_ok p).input _)

def n1_2_2 (p : Rad) : State :=
  recStep p 1 2 2 (n0_2_2 p) (n1_1_2 p) (n1_2_1 p) empty (n1_0_2 p) (n1_2_0 p) (n0_1_2 p) (n0_2_1 p) (n1_1_1 p)
theorem n1_2_2_ok (p : Rad) : Node p 1 2 2 (n1_2_2 p) :=
  advance 1 2 2 (by decide)
    ((n0_2_2_ok p).input _) ((n1_1_2_ok p).input _) ((n1_2_1_ok p).input _)
    (unused rfl) ((n1_0_2_ok p).input _) ((n1_2_0_ok p).input _)
    ((n0_1_2_ok p).input _) ((n0_2_1_ok p).input _) ((n1_1_1_ok p).input _)

def n1_2_3 (p : Rad) : State :=
  recStep p 1 2 3 (n0_2_3 p) (n1_1_3 p) (n1_2_2 p) empty (n1_0_3 p) (n1_2_1 p) (n0_1_3 p) (n0_2_2 p) (n1_1_2 p)
theorem n1_2_3_ok (p : Rad) : Node p 1 2 3 (n1_2_3 p) :=
  advance 1 2 3 (by decide)
    ((n0_2_3_ok p).input _) ((n1_1_3_ok p).input _) ((n1_2_2_ok p).input _)
    (unused rfl) ((n1_0_3_ok p).input _) ((n1_2_1_ok p).input _)
    ((n0_1_3_ok p).input _) ((n0_2_2_ok p).input _) ((n1_1_2_ok p).input _)

def n1_2_4 (p : Rad) : State :=
  recStep p 1 2 4 (n0_2_4 p) (n1_1_4 p) (n1_2_3 p) empty (n1_0_4 p) (n1_2_2 p) (n0_1_4 p) (n0_2_3 p) (n1_1_3 p)
theorem n1_2_4_ok (p : Rad) : Node p 1 2 4 (n1_2_4 p) :=
  advance 1 2 4 (by decide)
    ((n0_2_4_ok p).input _) ((n1_1_4_ok p).input _) ((n1_2_3_ok p).input _)
    (unused rfl) ((n1_0_4_ok p).input _) ((n1_2_2_ok p).input _)
    ((n0_1_4_ok p).input _) ((n0_2_3_ok p).input _) ((n1_1_3_ok p).input _)

def n1_2_5 (p : Rad) : State :=
  recStep p 1 2 5 (n0_2_5 p) (n1_1_5 p) (n1_2_4 p) empty (n1_0_5 p) (n1_2_3 p) (n0_1_5 p) (n0_2_4 p) (n1_1_4 p)
theorem n1_2_5_ok (p : Rad) : Node p 1 2 5 (n1_2_5 p) :=
  advance 1 2 5 (by decide)
    ((n0_2_5_ok p).input _) ((n1_1_5_ok p).input _) ((n1_2_4_ok p).input _)
    (unused rfl) ((n1_0_5_ok p).input _) ((n1_2_3_ok p).input _)
    ((n0_1_5_ok p).input _) ((n0_2_4_ok p).input _) ((n1_1_4_ok p).input _)

def n1_2_6 (p : Rad) : State :=
  recStep p 1 2 6 (n0_2_6 p) (n1_1_6 p) (n1_2_5 p) empty (n1_0_6 p) (n1_2_4 p) (n0_1_6 p) (n0_2_5 p) (n1_1_5 p)
theorem n1_2_6_ok (p : Rad) : Node p 1 2 6 (n1_2_6 p) :=
  advance 1 2 6 (by decide)
    ((n0_2_6_ok p).input _) ((n1_1_6_ok p).input _) ((n1_2_5_ok p).input _)
    (unused rfl) ((n1_0_6_ok p).input _) ((n1_2_4_ok p).input _)
    ((n0_1_6_ok p).input _) ((n0_2_5_ok p).input _) ((n1_1_5_ok p).input _)

def n1_2_7 (p : Rad) : State :=
  recStep p 1 2 7 (n0_2_7 p) (n1_1_7 p) (n1_2_6 p) empty (n1_0_7 p) (n1_2_5 p) (n0_1_7 p) (n0_2_6 p) (n1_1_6 p)
theorem n1_2_7_ok (p : Rad) : Node p 1 2 7 (n1_2_7 p) :=
  advance 1 2 7 (by decide)
    ((n0_2_7_ok p).input _) ((n1_1_7_ok p).input _) ((n1_2_6_ok p).input _)
    (unused rfl) ((n1_0_7_ok p).input _) ((n1_2_5_ok p).input _)
    ((n0_1_7_ok p).input _) ((n0_2_6_ok p).input _) ((n1_1_6_ok p).input _)

def n1_2_8 (p : Rad) : State :=
  recStep p 1 2 8 (n0_2_8 p) (n1_1_8 p) (n1_2_7 p) empty (n1_0_8 p) (n1_2_6 p) (n0_1_8 p) (n0_2_7 p) (n1_1_7 p)
theorem n1_2_8_ok (p : Rad) : Node p 1 2 8 (n1_2_8 p) :=
  advance 1 2 8 (by decide)
    ((n0_2_8_ok p).input _) ((n1_1_8_ok p).input _) ((n1_2_7_ok p).input _)
    (unused rfl) ((n1_0_8_ok p).input _) ((n1_2_6_ok p).input _)
    ((n0_1_8_ok p).input _) ((n0_2_7_ok p).input _) ((n1_1_7_ok p).input _)

def n1_2_9 (p : Rad) : State :=
  recStep p 1 2 9 (n0_2_9 p) (n1_1_9 p) (n1_2_8 p) empty (n1_0_9 p) (n1_2_7 p) (n0_1_9 p) (n0_2_8 p) (n1_1_8 p)
theorem n1_2_9_ok (p : Rad) : Node p 1 2 9 (n1_2_9 p) :=
  advance 1 2 9 (by decide)
    ((n0_2_9_ok p).input _) ((n1_1_9_ok p).input _) ((n1_2_8_ok p).input _)
    (unused rfl) ((n1_0_9_ok p).input _) ((n1_2_7_ok p).input _)
    ((n0_1_9_ok p).input _) ((n0_2_8_ok p).input _) ((n1_1_8_ok p).input _)

def n1_3_0 (p : Rad) : State :=
  recStep p 1 3 0 (n0_3_0 p) (n1_2_0 p) empty empty (n1_1_0 p) empty (n0_2_0 p) empty empty
theorem n1_3_0_ok (p : Rad) : Node p 1 3 0 (n1_3_0 p) :=
  advance 1 3 0 (by decide)
    ((n0_3_0_ok p).input _) ((n1_2_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_1_0_ok p).input _) (unused rfl)
    ((n0_2_0_ok p).input _) (unused rfl) (unused rfl)

def n1_3_1 (p : Rad) : State :=
  recStep p 1 3 1 (n0_3_1 p) (n1_2_1 p) (n1_3_0 p) empty (n1_1_1 p) empty (n0_2_1 p) (n0_3_0 p) (n1_2_0 p)
theorem n1_3_1_ok (p : Rad) : Node p 1 3 1 (n1_3_1 p) :=
  advance 1 3 1 (by decide)
    ((n0_3_1_ok p).input _) ((n1_2_1_ok p).input _) ((n1_3_0_ok p).input _)
    (unused rfl) ((n1_1_1_ok p).input _) (unused rfl)
    ((n0_2_1_ok p).input _) ((n0_3_0_ok p).input _) ((n1_2_0_ok p).input _)

def n1_3_2 (p : Rad) : State :=
  recStep p 1 3 2 (n0_3_2 p) (n1_2_2 p) (n1_3_1 p) empty (n1_1_2 p) (n1_3_0 p) (n0_2_2 p) (n0_3_1 p) (n1_2_1 p)
theorem n1_3_2_ok (p : Rad) : Node p 1 3 2 (n1_3_2 p) :=
  advance 1 3 2 (by decide)
    ((n0_3_2_ok p).input _) ((n1_2_2_ok p).input _) ((n1_3_1_ok p).input _)
    (unused rfl) ((n1_1_2_ok p).input _) ((n1_3_0_ok p).input _)
    ((n0_2_2_ok p).input _) ((n0_3_1_ok p).input _) ((n1_2_1_ok p).input _)

def n1_3_3 (p : Rad) : State :=
  recStep p 1 3 3 (n0_3_3 p) (n1_2_3 p) (n1_3_2 p) empty (n1_1_3 p) (n1_3_1 p) (n0_2_3 p) (n0_3_2 p) (n1_2_2 p)
theorem n1_3_3_ok (p : Rad) : Node p 1 3 3 (n1_3_3 p) :=
  advance 1 3 3 (by decide)
    ((n0_3_3_ok p).input _) ((n1_2_3_ok p).input _) ((n1_3_2_ok p).input _)
    (unused rfl) ((n1_1_3_ok p).input _) ((n1_3_1_ok p).input _)
    ((n0_2_3_ok p).input _) ((n0_3_2_ok p).input _) ((n1_2_2_ok p).input _)

def n1_3_4 (p : Rad) : State :=
  recStep p 1 3 4 (n0_3_4 p) (n1_2_4 p) (n1_3_3 p) empty (n1_1_4 p) (n1_3_2 p) (n0_2_4 p) (n0_3_3 p) (n1_2_3 p)
theorem n1_3_4_ok (p : Rad) : Node p 1 3 4 (n1_3_4 p) :=
  advance 1 3 4 (by decide)
    ((n0_3_4_ok p).input _) ((n1_2_4_ok p).input _) ((n1_3_3_ok p).input _)
    (unused rfl) ((n1_1_4_ok p).input _) ((n1_3_2_ok p).input _)
    ((n0_2_4_ok p).input _) ((n0_3_3_ok p).input _) ((n1_2_3_ok p).input _)

def n1_3_5 (p : Rad) : State :=
  recStep p 1 3 5 (n0_3_5 p) (n1_2_5 p) (n1_3_4 p) empty (n1_1_5 p) (n1_3_3 p) (n0_2_5 p) (n0_3_4 p) (n1_2_4 p)
theorem n1_3_5_ok (p : Rad) : Node p 1 3 5 (n1_3_5 p) :=
  advance 1 3 5 (by decide)
    ((n0_3_5_ok p).input _) ((n1_2_5_ok p).input _) ((n1_3_4_ok p).input _)
    (unused rfl) ((n1_1_5_ok p).input _) ((n1_3_3_ok p).input _)
    ((n0_2_5_ok p).input _) ((n0_3_4_ok p).input _) ((n1_2_4_ok p).input _)

def n1_3_6 (p : Rad) : State :=
  recStep p 1 3 6 (n0_3_6 p) (n1_2_6 p) (n1_3_5 p) empty (n1_1_6 p) (n1_3_4 p) (n0_2_6 p) (n0_3_5 p) (n1_2_5 p)
theorem n1_3_6_ok (p : Rad) : Node p 1 3 6 (n1_3_6 p) :=
  advance 1 3 6 (by decide)
    ((n0_3_6_ok p).input _) ((n1_2_6_ok p).input _) ((n1_3_5_ok p).input _)
    (unused rfl) ((n1_1_6_ok p).input _) ((n1_3_4_ok p).input _)
    ((n0_2_6_ok p).input _) ((n0_3_5_ok p).input _) ((n1_2_5_ok p).input _)

def n1_3_7 (p : Rad) : State :=
  recStep p 1 3 7 (n0_3_7 p) (n1_2_7 p) (n1_3_6 p) empty (n1_1_7 p) (n1_3_5 p) (n0_2_7 p) (n0_3_6 p) (n1_2_6 p)
theorem n1_3_7_ok (p : Rad) : Node p 1 3 7 (n1_3_7 p) :=
  advance 1 3 7 (by decide)
    ((n0_3_7_ok p).input _) ((n1_2_7_ok p).input _) ((n1_3_6_ok p).input _)
    (unused rfl) ((n1_1_7_ok p).input _) ((n1_3_5_ok p).input _)
    ((n0_2_7_ok p).input _) ((n0_3_6_ok p).input _) ((n1_2_6_ok p).input _)

def n1_3_8 (p : Rad) : State :=
  recStep p 1 3 8 (n0_3_8 p) (n1_2_8 p) (n1_3_7 p) empty (n1_1_8 p) (n1_3_6 p) (n0_2_8 p) (n0_3_7 p) (n1_2_7 p)
theorem n1_3_8_ok (p : Rad) : Node p 1 3 8 (n1_3_8 p) :=
  advance 1 3 8 (by decide)
    ((n0_3_8_ok p).input _) ((n1_2_8_ok p).input _) ((n1_3_7_ok p).input _)
    (unused rfl) ((n1_1_8_ok p).input _) ((n1_3_6_ok p).input _)
    ((n0_2_8_ok p).input _) ((n0_3_7_ok p).input _) ((n1_2_7_ok p).input _)

def n1_3_9 (p : Rad) : State :=
  recStep p 1 3 9 (n0_3_9 p) (n1_2_9 p) (n1_3_8 p) empty (n1_1_9 p) (n1_3_7 p) (n0_2_9 p) (n0_3_8 p) (n1_2_8 p)
theorem n1_3_9_ok (p : Rad) : Node p 1 3 9 (n1_3_9 p) :=
  advance 1 3 9 (by decide)
    ((n0_3_9_ok p).input _) ((n1_2_9_ok p).input _) ((n1_3_8_ok p).input _)
    (unused rfl) ((n1_1_9_ok p).input _) ((n1_3_7_ok p).input _)
    ((n0_2_9_ok p).input _) ((n0_3_8_ok p).input _) ((n1_2_8_ok p).input _)

def n1_4_0 (p : Rad) : State :=
  recStep p 1 4 0 (n0_4_0 p) (n1_3_0 p) empty empty (n1_2_0 p) empty (n0_3_0 p) empty empty
theorem n1_4_0_ok (p : Rad) : Node p 1 4 0 (n1_4_0 p) :=
  advance 1 4 0 (by decide)
    ((n0_4_0_ok p).input _) ((n1_3_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_2_0_ok p).input _) (unused rfl)
    ((n0_3_0_ok p).input _) (unused rfl) (unused rfl)

def n1_4_1 (p : Rad) : State :=
  recStep p 1 4 1 (n0_4_1 p) (n1_3_1 p) (n1_4_0 p) empty (n1_2_1 p) empty (n0_3_1 p) (n0_4_0 p) (n1_3_0 p)
theorem n1_4_1_ok (p : Rad) : Node p 1 4 1 (n1_4_1 p) :=
  advance 1 4 1 (by decide)
    ((n0_4_1_ok p).input _) ((n1_3_1_ok p).input _) ((n1_4_0_ok p).input _)
    (unused rfl) ((n1_2_1_ok p).input _) (unused rfl)
    ((n0_3_1_ok p).input _) ((n0_4_0_ok p).input _) ((n1_3_0_ok p).input _)

def n1_4_2 (p : Rad) : State :=
  recStep p 1 4 2 (n0_4_2 p) (n1_3_2 p) (n1_4_1 p) empty (n1_2_2 p) (n1_4_0 p) (n0_3_2 p) (n0_4_1 p) (n1_3_1 p)
theorem n1_4_2_ok (p : Rad) : Node p 1 4 2 (n1_4_2 p) :=
  advance 1 4 2 (by decide)
    ((n0_4_2_ok p).input _) ((n1_3_2_ok p).input _) ((n1_4_1_ok p).input _)
    (unused rfl) ((n1_2_2_ok p).input _) ((n1_4_0_ok p).input _)
    ((n0_3_2_ok p).input _) ((n0_4_1_ok p).input _) ((n1_3_1_ok p).input _)

def n1_4_3 (p : Rad) : State :=
  recStep p 1 4 3 (n0_4_3 p) (n1_3_3 p) (n1_4_2 p) empty (n1_2_3 p) (n1_4_1 p) (n0_3_3 p) (n0_4_2 p) (n1_3_2 p)
theorem n1_4_3_ok (p : Rad) : Node p 1 4 3 (n1_4_3 p) :=
  advance 1 4 3 (by decide)
    ((n0_4_3_ok p).input _) ((n1_3_3_ok p).input _) ((n1_4_2_ok p).input _)
    (unused rfl) ((n1_2_3_ok p).input _) ((n1_4_1_ok p).input _)
    ((n0_3_3_ok p).input _) ((n0_4_2_ok p).input _) ((n1_3_2_ok p).input _)

def n1_4_4 (p : Rad) : State :=
  recStep p 1 4 4 (n0_4_4 p) (n1_3_4 p) (n1_4_3 p) empty (n1_2_4 p) (n1_4_2 p) (n0_3_4 p) (n0_4_3 p) (n1_3_3 p)
theorem n1_4_4_ok (p : Rad) : Node p 1 4 4 (n1_4_4 p) :=
  advance 1 4 4 (by decide)
    ((n0_4_4_ok p).input _) ((n1_3_4_ok p).input _) ((n1_4_3_ok p).input _)
    (unused rfl) ((n1_2_4_ok p).input _) ((n1_4_2_ok p).input _)
    ((n0_3_4_ok p).input _) ((n0_4_3_ok p).input _) ((n1_3_3_ok p).input _)

def n1_4_5 (p : Rad) : State :=
  recStep p 1 4 5 (n0_4_5 p) (n1_3_5 p) (n1_4_4 p) empty (n1_2_5 p) (n1_4_3 p) (n0_3_5 p) (n0_4_4 p) (n1_3_4 p)
theorem n1_4_5_ok (p : Rad) : Node p 1 4 5 (n1_4_5 p) :=
  advance 1 4 5 (by decide)
    ((n0_4_5_ok p).input _) ((n1_3_5_ok p).input _) ((n1_4_4_ok p).input _)
    (unused rfl) ((n1_2_5_ok p).input _) ((n1_4_3_ok p).input _)
    ((n0_3_5_ok p).input _) ((n0_4_4_ok p).input _) ((n1_3_4_ok p).input _)

def n1_4_6 (p : Rad) : State :=
  recStep p 1 4 6 (n0_4_6 p) (n1_3_6 p) (n1_4_5 p) empty (n1_2_6 p) (n1_4_4 p) (n0_3_6 p) (n0_4_5 p) (n1_3_5 p)
theorem n1_4_6_ok (p : Rad) : Node p 1 4 6 (n1_4_6 p) :=
  advance 1 4 6 (by decide)
    ((n0_4_6_ok p).input _) ((n1_3_6_ok p).input _) ((n1_4_5_ok p).input _)
    (unused rfl) ((n1_2_6_ok p).input _) ((n1_4_4_ok p).input _)
    ((n0_3_6_ok p).input _) ((n0_4_5_ok p).input _) ((n1_3_5_ok p).input _)

def n1_4_7 (p : Rad) : State :=
  recStep p 1 4 7 (n0_4_7 p) (n1_3_7 p) (n1_4_6 p) empty (n1_2_7 p) (n1_4_5 p) (n0_3_7 p) (n0_4_6 p) (n1_3_6 p)
theorem n1_4_7_ok (p : Rad) : Node p 1 4 7 (n1_4_7 p) :=
  advance 1 4 7 (by decide)
    ((n0_4_7_ok p).input _) ((n1_3_7_ok p).input _) ((n1_4_6_ok p).input _)
    (unused rfl) ((n1_2_7_ok p).input _) ((n1_4_5_ok p).input _)
    ((n0_3_7_ok p).input _) ((n0_4_6_ok p).input _) ((n1_3_6_ok p).input _)

def n1_5_0 (p : Rad) : State :=
  recStep p 1 5 0 (n0_5_0 p) (n1_4_0 p) empty empty (n1_3_0 p) empty (n0_4_0 p) empty empty
theorem n1_5_0_ok (p : Rad) : Node p 1 5 0 (n1_5_0 p) :=
  advance 1 5 0 (by decide)
    ((n0_5_0_ok p).input _) ((n1_4_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_3_0_ok p).input _) (unused rfl)
    ((n0_4_0_ok p).input _) (unused rfl) (unused rfl)

def n1_5_1 (p : Rad) : State :=
  recStep p 1 5 1 (n0_5_1 p) (n1_4_1 p) (n1_5_0 p) empty (n1_3_1 p) empty (n0_4_1 p) (n0_5_0 p) (n1_4_0 p)
theorem n1_5_1_ok (p : Rad) : Node p 1 5 1 (n1_5_1 p) :=
  advance 1 5 1 (by decide)
    ((n0_5_1_ok p).input _) ((n1_4_1_ok p).input _) ((n1_5_0_ok p).input _)
    (unused rfl) ((n1_3_1_ok p).input _) (unused rfl)
    ((n0_4_1_ok p).input _) ((n0_5_0_ok p).input _) ((n1_4_0_ok p).input _)

def n1_5_2 (p : Rad) : State :=
  recStep p 1 5 2 (n0_5_2 p) (n1_4_2 p) (n1_5_1 p) empty (n1_3_2 p) (n1_5_0 p) (n0_4_2 p) (n0_5_1 p) (n1_4_1 p)
theorem n1_5_2_ok (p : Rad) : Node p 1 5 2 (n1_5_2 p) :=
  advance 1 5 2 (by decide)
    ((n0_5_2_ok p).input _) ((n1_4_2_ok p).input _) ((n1_5_1_ok p).input _)
    (unused rfl) ((n1_3_2_ok p).input _) ((n1_5_0_ok p).input _)
    ((n0_4_2_ok p).input _) ((n0_5_1_ok p).input _) ((n1_4_1_ok p).input _)

def n1_5_3 (p : Rad) : State :=
  recStep p 1 5 3 (n0_5_3 p) (n1_4_3 p) (n1_5_2 p) empty (n1_3_3 p) (n1_5_1 p) (n0_4_3 p) (n0_5_2 p) (n1_4_2 p)
theorem n1_5_3_ok (p : Rad) : Node p 1 5 3 (n1_5_3 p) :=
  advance 1 5 3 (by decide)
    ((n0_5_3_ok p).input _) ((n1_4_3_ok p).input _) ((n1_5_2_ok p).input _)
    (unused rfl) ((n1_3_3_ok p).input _) ((n1_5_1_ok p).input _)
    ((n0_4_3_ok p).input _) ((n0_5_2_ok p).input _) ((n1_4_2_ok p).input _)

def n1_5_4 (p : Rad) : State :=
  recStep p 1 5 4 (n0_5_4 p) (n1_4_4 p) (n1_5_3 p) empty (n1_3_4 p) (n1_5_2 p) (n0_4_4 p) (n0_5_3 p) (n1_4_3 p)
theorem n1_5_4_ok (p : Rad) : Node p 1 5 4 (n1_5_4 p) :=
  advance 1 5 4 (by decide)
    ((n0_5_4_ok p).input _) ((n1_4_4_ok p).input _) ((n1_5_3_ok p).input _)
    (unused rfl) ((n1_3_4_ok p).input _) ((n1_5_2_ok p).input _)
    ((n0_4_4_ok p).input _) ((n0_5_3_ok p).input _) ((n1_4_3_ok p).input _)

def n1_5_5 (p : Rad) : State :=
  recStep p 1 5 5 (n0_5_5 p) (n1_4_5 p) (n1_5_4 p) empty (n1_3_5 p) (n1_5_3 p) (n0_4_5 p) (n0_5_4 p) (n1_4_4 p)
theorem n1_5_5_ok (p : Rad) : Node p 1 5 5 (n1_5_5 p) :=
  advance 1 5 5 (by decide)
    ((n0_5_5_ok p).input _) ((n1_4_5_ok p).input _) ((n1_5_4_ok p).input _)
    (unused rfl) ((n1_3_5_ok p).input _) ((n1_5_3_ok p).input _)
    ((n0_4_5_ok p).input _) ((n0_5_4_ok p).input _) ((n1_4_4_ok p).input _)

def n1_5_6 (p : Rad) : State :=
  recStep p 1 5 6 (n0_5_6 p) (n1_4_6 p) (n1_5_5 p) empty (n1_3_6 p) (n1_5_4 p) (n0_4_6 p) (n0_5_5 p) (n1_4_5 p)
theorem n1_5_6_ok (p : Rad) : Node p 1 5 6 (n1_5_6 p) :=
  advance 1 5 6 (by decide)
    ((n0_5_6_ok p).input _) ((n1_4_6_ok p).input _) ((n1_5_5_ok p).input _)
    (unused rfl) ((n1_3_6_ok p).input _) ((n1_5_4_ok p).input _)
    ((n0_4_6_ok p).input _) ((n0_5_5_ok p).input _) ((n1_4_5_ok p).input _)

def n1_5_7 (p : Rad) : State :=
  recStep p 1 5 7 (n0_5_7 p) (n1_4_7 p) (n1_5_6 p) empty (n1_3_7 p) (n1_5_5 p) (n0_4_7 p) (n0_5_6 p) (n1_4_6 p)
theorem n1_5_7_ok (p : Rad) : Node p 1 5 7 (n1_5_7 p) :=
  advance 1 5 7 (by decide)
    ((n0_5_7_ok p).input _) ((n1_4_7_ok p).input _) ((n1_5_6_ok p).input _)
    (unused rfl) ((n1_3_7_ok p).input _) ((n1_5_5_ok p).input _)
    ((n0_4_7_ok p).input _) ((n0_5_6_ok p).input _) ((n1_4_6_ok p).input _)

def n1_6_0 (p : Rad) : State :=
  recStep p 1 6 0 (n0_6_0 p) (n1_5_0 p) empty empty (n1_4_0 p) empty (n0_5_0 p) empty empty
theorem n1_6_0_ok (p : Rad) : Node p 1 6 0 (n1_6_0 p) :=
  advance 1 6 0 (by decide)
    ((n0_6_0_ok p).input _) ((n1_5_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_4_0_ok p).input _) (unused rfl)
    ((n0_5_0_ok p).input _) (unused rfl) (unused rfl)

def n1_6_1 (p : Rad) : State :=
  recStep p 1 6 1 (n0_6_1 p) (n1_5_1 p) (n1_6_0 p) empty (n1_4_1 p) empty (n0_5_1 p) (n0_6_0 p) (n1_5_0 p)
theorem n1_6_1_ok (p : Rad) : Node p 1 6 1 (n1_6_1 p) :=
  advance 1 6 1 (by decide)
    ((n0_6_1_ok p).input _) ((n1_5_1_ok p).input _) ((n1_6_0_ok p).input _)
    (unused rfl) ((n1_4_1_ok p).input _) (unused rfl)
    ((n0_5_1_ok p).input _) ((n0_6_0_ok p).input _) ((n1_5_0_ok p).input _)

def n1_6_2 (p : Rad) : State :=
  recStep p 1 6 2 (n0_6_2 p) (n1_5_2 p) (n1_6_1 p) empty (n1_4_2 p) (n1_6_0 p) (n0_5_2 p) (n0_6_1 p) (n1_5_1 p)
theorem n1_6_2_ok (p : Rad) : Node p 1 6 2 (n1_6_2 p) :=
  advance 1 6 2 (by decide)
    ((n0_6_2_ok p).input _) ((n1_5_2_ok p).input _) ((n1_6_1_ok p).input _)
    (unused rfl) ((n1_4_2_ok p).input _) ((n1_6_0_ok p).input _)
    ((n0_5_2_ok p).input _) ((n0_6_1_ok p).input _) ((n1_5_1_ok p).input _)

def n1_6_3 (p : Rad) : State :=
  recStep p 1 6 3 (n0_6_3 p) (n1_5_3 p) (n1_6_2 p) empty (n1_4_3 p) (n1_6_1 p) (n0_5_3 p) (n0_6_2 p) (n1_5_2 p)
theorem n1_6_3_ok (p : Rad) : Node p 1 6 3 (n1_6_3 p) :=
  advance 1 6 3 (by decide)
    ((n0_6_3_ok p).input _) ((n1_5_3_ok p).input _) ((n1_6_2_ok p).input _)
    (unused rfl) ((n1_4_3_ok p).input _) ((n1_6_1_ok p).input _)
    ((n0_5_3_ok p).input _) ((n0_6_2_ok p).input _) ((n1_5_2_ok p).input _)

def n1_6_4 (p : Rad) : State :=
  recStep p 1 6 4 (n0_6_4 p) (n1_5_4 p) (n1_6_3 p) empty (n1_4_4 p) (n1_6_2 p) (n0_5_4 p) (n0_6_3 p) (n1_5_3 p)
theorem n1_6_4_ok (p : Rad) : Node p 1 6 4 (n1_6_4 p) :=
  advance 1 6 4 (by decide)
    ((n0_6_4_ok p).input _) ((n1_5_4_ok p).input _) ((n1_6_3_ok p).input _)
    (unused rfl) ((n1_4_4_ok p).input _) ((n1_6_2_ok p).input _)
    ((n0_5_4_ok p).input _) ((n0_6_3_ok p).input _) ((n1_5_3_ok p).input _)

def n1_6_5 (p : Rad) : State :=
  recStep p 1 6 5 (n0_6_5 p) (n1_5_5 p) (n1_6_4 p) empty (n1_4_5 p) (n1_6_3 p) (n0_5_5 p) (n0_6_4 p) (n1_5_4 p)
theorem n1_6_5_ok (p : Rad) : Node p 1 6 5 (n1_6_5 p) :=
  advance 1 6 5 (by decide)
    ((n0_6_5_ok p).input _) ((n1_5_5_ok p).input _) ((n1_6_4_ok p).input _)
    (unused rfl) ((n1_4_5_ok p).input _) ((n1_6_3_ok p).input _)
    ((n0_5_5_ok p).input _) ((n0_6_4_ok p).input _) ((n1_5_4_ok p).input _)

def n1_7_0 (p : Rad) : State :=
  recStep p 1 7 0 (n0_7_0 p) (n1_6_0 p) empty empty (n1_5_0 p) empty (n0_6_0 p) empty empty
theorem n1_7_0_ok (p : Rad) : Node p 1 7 0 (n1_7_0 p) :=
  advance 1 7 0 (by decide)
    ((n0_7_0_ok p).input _) ((n1_6_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_5_0_ok p).input _) (unused rfl)
    ((n0_6_0_ok p).input _) (unused rfl) (unused rfl)

def n1_7_1 (p : Rad) : State :=
  recStep p 1 7 1 (n0_7_1 p) (n1_6_1 p) (n1_7_0 p) empty (n1_5_1 p) empty (n0_6_1 p) (n0_7_0 p) (n1_6_0 p)
theorem n1_7_1_ok (p : Rad) : Node p 1 7 1 (n1_7_1 p) :=
  advance 1 7 1 (by decide)
    ((n0_7_1_ok p).input _) ((n1_6_1_ok p).input _) ((n1_7_0_ok p).input _)
    (unused rfl) ((n1_5_1_ok p).input _) (unused rfl)
    ((n0_6_1_ok p).input _) ((n0_7_0_ok p).input _) ((n1_6_0_ok p).input _)

def n1_7_2 (p : Rad) : State :=
  recStep p 1 7 2 (n0_7_2 p) (n1_6_2 p) (n1_7_1 p) empty (n1_5_2 p) (n1_7_0 p) (n0_6_2 p) (n0_7_1 p) (n1_6_1 p)
theorem n1_7_2_ok (p : Rad) : Node p 1 7 2 (n1_7_2 p) :=
  advance 1 7 2 (by decide)
    ((n0_7_2_ok p).input _) ((n1_6_2_ok p).input _) ((n1_7_1_ok p).input _)
    (unused rfl) ((n1_5_2_ok p).input _) ((n1_7_0_ok p).input _)
    ((n0_6_2_ok p).input _) ((n0_7_1_ok p).input _) ((n1_6_1_ok p).input _)

def n1_7_3 (p : Rad) : State :=
  recStep p 1 7 3 (n0_7_3 p) (n1_6_3 p) (n1_7_2 p) empty (n1_5_3 p) (n1_7_1 p) (n0_6_3 p) (n0_7_2 p) (n1_6_2 p)
theorem n1_7_3_ok (p : Rad) : Node p 1 7 3 (n1_7_3 p) :=
  advance 1 7 3 (by decide)
    ((n0_7_3_ok p).input _) ((n1_6_3_ok p).input _) ((n1_7_2_ok p).input _)
    (unused rfl) ((n1_5_3_ok p).input _) ((n1_7_1_ok p).input _)
    ((n0_6_3_ok p).input _) ((n0_7_2_ok p).input _) ((n1_6_2_ok p).input _)

def n1_7_4 (p : Rad) : State :=
  recStep p 1 7 4 (n0_7_4 p) (n1_6_4 p) (n1_7_3 p) empty (n1_5_4 p) (n1_7_2 p) (n0_6_4 p) (n0_7_3 p) (n1_6_3 p)
theorem n1_7_4_ok (p : Rad) : Node p 1 7 4 (n1_7_4 p) :=
  advance 1 7 4 (by decide)
    ((n0_7_4_ok p).input _) ((n1_6_4_ok p).input _) ((n1_7_3_ok p).input _)
    (unused rfl) ((n1_5_4_ok p).input _) ((n1_7_2_ok p).input _)
    ((n0_6_4_ok p).input _) ((n0_7_3_ok p).input _) ((n1_6_3_ok p).input _)

def n1_7_5 (p : Rad) : State :=
  recStep p 1 7 5 (n0_7_5 p) (n1_6_5 p) (n1_7_4 p) empty (n1_5_5 p) (n1_7_3 p) (n0_6_5 p) (n0_7_4 p) (n1_6_4 p)
theorem n1_7_5_ok (p : Rad) : Node p 1 7 5 (n1_7_5 p) :=
  advance 1 7 5 (by decide)
    ((n0_7_5_ok p).input _) ((n1_6_5_ok p).input _) ((n1_7_4_ok p).input _)
    (unused rfl) ((n1_5_5_ok p).input _) ((n1_7_3_ok p).input _)
    ((n0_6_5_ok p).input _) ((n0_7_4_ok p).input _) ((n1_6_4_ok p).input _)

def n1_8_0 (p : Rad) : State :=
  recStep p 1 8 0 (n0_8_0 p) (n1_7_0 p) empty empty (n1_6_0 p) empty (n0_7_0 p) empty empty
theorem n1_8_0_ok (p : Rad) : Node p 1 8 0 (n1_8_0 p) :=
  advance 1 8 0 (by decide)
    ((n0_8_0_ok p).input _) ((n1_7_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_6_0_ok p).input _) (unused rfl)
    ((n0_7_0_ok p).input _) (unused rfl) (unused rfl)

def n1_8_1 (p : Rad) : State :=
  recStep p 1 8 1 (n0_8_1 p) (n1_7_1 p) (n1_8_0 p) empty (n1_6_1 p) empty (n0_7_1 p) (n0_8_0 p) (n1_7_0 p)
theorem n1_8_1_ok (p : Rad) : Node p 1 8 1 (n1_8_1 p) :=
  advance 1 8 1 (by decide)
    ((n0_8_1_ok p).input _) ((n1_7_1_ok p).input _) ((n1_8_0_ok p).input _)
    (unused rfl) ((n1_6_1_ok p).input _) (unused rfl)
    ((n0_7_1_ok p).input _) ((n0_8_0_ok p).input _) ((n1_7_0_ok p).input _)

def n1_8_2 (p : Rad) : State :=
  recStep p 1 8 2 (n0_8_2 p) (n1_7_2 p) (n1_8_1 p) empty (n1_6_2 p) (n1_8_0 p) (n0_7_2 p) (n0_8_1 p) (n1_7_1 p)
theorem n1_8_2_ok (p : Rad) : Node p 1 8 2 (n1_8_2 p) :=
  advance 1 8 2 (by decide)
    ((n0_8_2_ok p).input _) ((n1_7_2_ok p).input _) ((n1_8_1_ok p).input _)
    (unused rfl) ((n1_6_2_ok p).input _) ((n1_8_0_ok p).input _)
    ((n0_7_2_ok p).input _) ((n0_8_1_ok p).input _) ((n1_7_1_ok p).input _)

def n1_8_3 (p : Rad) : State :=
  recStep p 1 8 3 (n0_8_3 p) (n1_7_3 p) (n1_8_2 p) empty (n1_6_3 p) (n1_8_1 p) (n0_7_3 p) (n0_8_2 p) (n1_7_2 p)
theorem n1_8_3_ok (p : Rad) : Node p 1 8 3 (n1_8_3 p) :=
  advance 1 8 3 (by decide)
    ((n0_8_3_ok p).input _) ((n1_7_3_ok p).input _) ((n1_8_2_ok p).input _)
    (unused rfl) ((n1_6_3_ok p).input _) ((n1_8_1_ok p).input _)
    ((n0_7_3_ok p).input _) ((n0_8_2_ok p).input _) ((n1_7_2_ok p).input _)

def n1_9_0 (p : Rad) : State :=
  recStep p 1 9 0 (n0_9_0 p) (n1_8_0 p) empty empty (n1_7_0 p) empty (n0_8_0 p) empty empty
theorem n1_9_0_ok (p : Rad) : Node p 1 9 0 (n1_9_0 p) :=
  advance 1 9 0 (by decide)
    ((n0_9_0_ok p).input _) ((n1_8_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_7_0_ok p).input _) (unused rfl)
    ((n0_8_0_ok p).input _) (unused rfl) (unused rfl)

def n1_9_1 (p : Rad) : State :=
  recStep p 1 9 1 (n0_9_1 p) (n1_8_1 p) (n1_9_0 p) empty (n1_7_1 p) empty (n0_8_1 p) (n0_9_0 p) (n1_8_0 p)
theorem n1_9_1_ok (p : Rad) : Node p 1 9 1 (n1_9_1 p) :=
  advance 1 9 1 (by decide)
    ((n0_9_1_ok p).input _) ((n1_8_1_ok p).input _) ((n1_9_0_ok p).input _)
    (unused rfl) ((n1_7_1_ok p).input _) (unused rfl)
    ((n0_8_1_ok p).input _) ((n0_9_0_ok p).input _) ((n1_8_0_ok p).input _)

def n1_9_2 (p : Rad) : State :=
  recStep p 1 9 2 (n0_9_2 p) (n1_8_2 p) (n1_9_1 p) empty (n1_7_2 p) (n1_9_0 p) (n0_8_2 p) (n0_9_1 p) (n1_8_1 p)
theorem n1_9_2_ok (p : Rad) : Node p 1 9 2 (n1_9_2 p) :=
  advance 1 9 2 (by decide)
    ((n0_9_2_ok p).input _) ((n1_8_2_ok p).input _) ((n1_9_1_ok p).input _)
    (unused rfl) ((n1_7_2_ok p).input _) ((n1_9_0_ok p).input _)
    ((n0_8_2_ok p).input _) ((n0_9_1_ok p).input _) ((n1_8_1_ok p).input _)

def n1_9_3 (p : Rad) : State :=
  recStep p 1 9 3 (n0_9_3 p) (n1_8_3 p) (n1_9_2 p) empty (n1_7_3 p) (n1_9_1 p) (n0_8_3 p) (n0_9_2 p) (n1_8_2 p)
theorem n1_9_3_ok (p : Rad) : Node p 1 9 3 (n1_9_3 p) :=
  advance 1 9 3 (by decide)
    ((n0_9_3_ok p).input _) ((n1_8_3_ok p).input _) ((n1_9_2_ok p).input _)
    (unused rfl) ((n1_7_3_ok p).input _) ((n1_9_1_ok p).input _)
    ((n0_8_3_ok p).input _) ((n0_9_2_ok p).input _) ((n1_8_2_ok p).input _)

def n1_10_0 (p : Rad) : State :=
  recStep p 1 10 0 (n0_10_0 p) (n1_9_0 p) empty empty (n1_8_0 p) empty (n0_9_0 p) empty empty
theorem n1_10_0_ok (p : Rad) : Node p 1 10 0 (n1_10_0 p) :=
  advance 1 10 0 (by decide)
    ((n0_10_0_ok p).input _) ((n1_9_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_8_0_ok p).input _) (unused rfl)
    ((n0_9_0_ok p).input _) (unused rfl) (unused rfl)

def n1_10_1 (p : Rad) : State :=
  recStep p 1 10 1 (n0_10_1 p) (n1_9_1 p) (n1_10_0 p) empty (n1_8_1 p) empty (n0_9_1 p) (n0_10_0 p) (n1_9_0 p)
theorem n1_10_1_ok (p : Rad) : Node p 1 10 1 (n1_10_1 p) :=
  advance 1 10 1 (by decide)
    ((n0_10_1_ok p).input _) ((n1_9_1_ok p).input _) ((n1_10_0_ok p).input _)
    (unused rfl) ((n1_8_1_ok p).input _) (unused rfl)
    ((n0_9_1_ok p).input _) ((n0_10_0_ok p).input _) ((n1_9_0_ok p).input _)

def n1_11_0 (p : Rad) : State :=
  recStep p 1 11 0 (n0_11_0 p) (n1_10_0 p) empty empty (n1_9_0 p) empty (n0_10_0 p) empty empty
theorem n1_11_0_ok (p : Rad) : Node p 1 11 0 (n1_11_0 p) :=
  advance 1 11 0 (by decide)
    ((n0_11_0_ok p).input _) ((n1_10_0_ok p).input _) (unused rfl)
    (unused rfl) ((n1_9_0_ok p).input _) (unused rfl)
    ((n0_10_0_ok p).input _) (unused rfl) (unused rfl)

def n1_11_1 (p : Rad) : State :=
  recStep p 1 11 1 (n0_11_1 p) (n1_10_1 p) (n1_11_0 p) empty (n1_9_1 p) empty (n0_10_1 p) (n0_11_0 p) (n1_10_0 p)
theorem n1_11_1_ok (p : Rad) : Node p 1 11 1 (n1_11_1 p) :=
  advance 1 11 1 (by decide)
    ((n0_11_1_ok p).input _) ((n1_10_1_ok p).input _) ((n1_11_0_ok p).input _)
    (unused rfl) ((n1_9_1_ok p).input _) (unused rfl)
    ((n0_10_1_ok p).input _) ((n0_11_0_ok p).input _) ((n1_10_0_ok p).input _)

def n2_0_0 (p : Rad) : State :=
  recStep p 2 0 0 (n1_0_0 p) empty empty unit empty empty empty empty empty
theorem n2_0_0_ok (p : Rad) : Node p 2 0 0 (n2_0_0 p) :=
  advance 2 0 0 (by decide)
    ((n1_0_0_ok p).input _) (unused rfl) (unused rfl)
    ((start p).input _) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n2_0_1 (p : Rad) : State :=
  recStep p 2 0 1 (n1_0_1 p) empty (n2_0_0 p) (n0_0_1 p) empty empty empty (n1_0_0 p) empty
theorem n2_0_1_ok (p : Rad) : Node p 2 0 1 (n2_0_1 p) :=
  advance 2 0 1 (by decide)
    ((n1_0_1_ok p).input _) (unused rfl) ((n2_0_0_ok p).input _)
    ((n0_0_1_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) ((n1_0_0_ok p).input _) (unused rfl)

def n2_0_2 (p : Rad) : State :=
  recStep p 2 0 2 (n1_0_2 p) empty (n2_0_1 p) (n0_0_2 p) empty (n2_0_0 p) empty (n1_0_1 p) empty
theorem n2_0_2_ok (p : Rad) : Node p 2 0 2 (n2_0_2 p) :=
  advance 2 0 2 (by decide)
    ((n1_0_2_ok p).input _) (unused rfl) ((n2_0_1_ok p).input _)
    ((n0_0_2_ok p).input _) (unused rfl) ((n2_0_0_ok p).input _)
    (unused rfl) ((n1_0_1_ok p).input _) (unused rfl)

def n2_0_3 (p : Rad) : State :=
  recStep p 2 0 3 (n1_0_3 p) empty (n2_0_2 p) (n0_0_3 p) empty (n2_0_1 p) empty (n1_0_2 p) empty
theorem n2_0_3_ok (p : Rad) : Node p 2 0 3 (n2_0_3 p) :=
  advance 2 0 3 (by decide)
    ((n1_0_3_ok p).input _) (unused rfl) ((n2_0_2_ok p).input _)
    ((n0_0_3_ok p).input _) (unused rfl) ((n2_0_1_ok p).input _)
    (unused rfl) ((n1_0_2_ok p).input _) (unused rfl)

def n2_0_4 (p : Rad) : State :=
  recStep p 2 0 4 (n1_0_4 p) empty (n2_0_3 p) (n0_0_4 p) empty (n2_0_2 p) empty (n1_0_3 p) empty
theorem n2_0_4_ok (p : Rad) : Node p 2 0 4 (n2_0_4 p) :=
  advance 2 0 4 (by decide)
    ((n1_0_4_ok p).input _) (unused rfl) ((n2_0_3_ok p).input _)
    ((n0_0_4_ok p).input _) (unused rfl) ((n2_0_2_ok p).input _)
    (unused rfl) ((n1_0_3_ok p).input _) (unused rfl)

def n2_0_5 (p : Rad) : State :=
  recStep p 2 0 5 (n1_0_5 p) empty (n2_0_4 p) (n0_0_5 p) empty (n2_0_3 p) empty (n1_0_4 p) empty
theorem n2_0_5_ok (p : Rad) : Node p 2 0 5 (n2_0_5 p) :=
  advance 2 0 5 (by decide)
    ((n1_0_5_ok p).input _) (unused rfl) ((n2_0_4_ok p).input _)
    ((n0_0_5_ok p).input _) (unused rfl) ((n2_0_3_ok p).input _)
    (unused rfl) ((n1_0_4_ok p).input _) (unused rfl)

def n2_0_6 (p : Rad) : State :=
  recStep p 2 0 6 (n1_0_6 p) empty (n2_0_5 p) (n0_0_6 p) empty (n2_0_4 p) empty (n1_0_5 p) empty
theorem n2_0_6_ok (p : Rad) : Node p 2 0 6 (n2_0_6 p) :=
  advance 2 0 6 (by decide)
    ((n1_0_6_ok p).input _) (unused rfl) ((n2_0_5_ok p).input _)
    ((n0_0_6_ok p).input _) (unused rfl) ((n2_0_4_ok p).input _)
    (unused rfl) ((n1_0_5_ok p).input _) (unused rfl)

def n2_0_7 (p : Rad) : State :=
  recStep p 2 0 7 (n1_0_7 p) empty (n2_0_6 p) (n0_0_7 p) empty (n2_0_5 p) empty (n1_0_6 p) empty
theorem n2_0_7_ok (p : Rad) : Node p 2 0 7 (n2_0_7 p) :=
  advance 2 0 7 (by decide)
    ((n1_0_7_ok p).input _) (unused rfl) ((n2_0_6_ok p).input _)
    ((n0_0_7_ok p).input _) (unused rfl) ((n2_0_5_ok p).input _)
    (unused rfl) ((n1_0_6_ok p).input _) (unused rfl)

def n2_0_8 (p : Rad) : State :=
  recStep p 2 0 8 (n1_0_8 p) empty (n2_0_7 p) (n0_0_8 p) empty (n2_0_6 p) empty (n1_0_7 p) empty
theorem n2_0_8_ok (p : Rad) : Node p 2 0 8 (n2_0_8 p) :=
  advance 2 0 8 (by decide)
    ((n1_0_8_ok p).input _) (unused rfl) ((n2_0_7_ok p).input _)
    ((n0_0_8_ok p).input _) (unused rfl) ((n2_0_6_ok p).input _)
    (unused rfl) ((n1_0_7_ok p).input _) (unused rfl)

def n2_0_9 (p : Rad) : State :=
  recStep p 2 0 9 (n1_0_9 p) empty (n2_0_8 p) (n0_0_9 p) empty (n2_0_7 p) empty (n1_0_8 p) empty
theorem n2_0_9_ok (p : Rad) : Node p 2 0 9 (n2_0_9 p) :=
  advance 2 0 9 (by decide)
    ((n1_0_9_ok p).input _) (unused rfl) ((n2_0_8_ok p).input _)
    ((n0_0_9_ok p).input _) (unused rfl) ((n2_0_7_ok p).input _)
    (unused rfl) ((n1_0_8_ok p).input _) (unused rfl)

def n2_0_10 (p : Rad) : State :=
  recStep p 2 0 10 (n1_0_10 p) empty (n2_0_9 p) (n0_0_10 p) empty (n2_0_8 p) empty (n1_0_9 p) empty
theorem n2_0_10_ok (p : Rad) : Node p 2 0 10 (n2_0_10 p) :=
  advance 2 0 10 (by decide)
    ((n1_0_10_ok p).input _) (unused rfl) ((n2_0_9_ok p).input _)
    ((n0_0_10_ok p).input _) (unused rfl) ((n2_0_8_ok p).input _)
    (unused rfl) ((n1_0_9_ok p).input _) (unused rfl)

def n2_1_0 (p : Rad) : State :=
  recStep p 2 1 0 (n1_1_0 p) (n2_0_0 p) empty (n0_1_0 p) empty empty (n1_0_0 p) empty empty
theorem n2_1_0_ok (p : Rad) : Node p 2 1 0 (n2_1_0 p) :=
  advance 2 1 0 (by decide)
    ((n1_1_0_ok p).input _) ((n2_0_0_ok p).input _) (unused rfl)
    ((n0_1_0_ok p).input _) (unused rfl) (unused rfl)
    ((n1_0_0_ok p).input _) (unused rfl) (unused rfl)

def n2_1_1 (p : Rad) : State :=
  recStep p 2 1 1 (n1_1_1 p) (n2_0_1 p) (n2_1_0 p) (n0_1_1 p) empty empty (n1_0_1 p) (n1_1_0 p) (n2_0_0 p)
theorem n2_1_1_ok (p : Rad) : Node p 2 1 1 (n2_1_1 p) :=
  advance 2 1 1 (by decide)
    ((n1_1_1_ok p).input _) ((n2_0_1_ok p).input _) ((n2_1_0_ok p).input _)
    ((n0_1_1_ok p).input _) (unused rfl) (unused rfl)
    ((n1_0_1_ok p).input _) ((n1_1_0_ok p).input _) ((n2_0_0_ok p).input _)

def n2_1_2 (p : Rad) : State :=
  recStep p 2 1 2 (n1_1_2 p) (n2_0_2 p) (n2_1_1 p) (n0_1_2 p) empty (n2_1_0 p) (n1_0_2 p) (n1_1_1 p) (n2_0_1 p)
theorem n2_1_2_ok (p : Rad) : Node p 2 1 2 (n2_1_2 p) :=
  advance 2 1 2 (by decide)
    ((n1_1_2_ok p).input _) ((n2_0_2_ok p).input _) ((n2_1_1_ok p).input _)
    ((n0_1_2_ok p).input _) (unused rfl) ((n2_1_0_ok p).input _)
    ((n1_0_2_ok p).input _) ((n1_1_1_ok p).input _) ((n2_0_1_ok p).input _)

def n2_1_3 (p : Rad) : State :=
  recStep p 2 1 3 (n1_1_3 p) (n2_0_3 p) (n2_1_2 p) (n0_1_3 p) empty (n2_1_1 p) (n1_0_3 p) (n1_1_2 p) (n2_0_2 p)
theorem n2_1_3_ok (p : Rad) : Node p 2 1 3 (n2_1_3 p) :=
  advance 2 1 3 (by decide)
    ((n1_1_3_ok p).input _) ((n2_0_3_ok p).input _) ((n2_1_2_ok p).input _)
    ((n0_1_3_ok p).input _) (unused rfl) ((n2_1_1_ok p).input _)
    ((n1_0_3_ok p).input _) ((n1_1_2_ok p).input _) ((n2_0_2_ok p).input _)

def n2_1_4 (p : Rad) : State :=
  recStep p 2 1 4 (n1_1_4 p) (n2_0_4 p) (n2_1_3 p) (n0_1_4 p) empty (n2_1_2 p) (n1_0_4 p) (n1_1_3 p) (n2_0_3 p)
theorem n2_1_4_ok (p : Rad) : Node p 2 1 4 (n2_1_4 p) :=
  advance 2 1 4 (by decide)
    ((n1_1_4_ok p).input _) ((n2_0_4_ok p).input _) ((n2_1_3_ok p).input _)
    ((n0_1_4_ok p).input _) (unused rfl) ((n2_1_2_ok p).input _)
    ((n1_0_4_ok p).input _) ((n1_1_3_ok p).input _) ((n2_0_3_ok p).input _)

def n2_1_5 (p : Rad) : State :=
  recStep p 2 1 5 (n1_1_5 p) (n2_0_5 p) (n2_1_4 p) (n0_1_5 p) empty (n2_1_3 p) (n1_0_5 p) (n1_1_4 p) (n2_0_4 p)
theorem n2_1_5_ok (p : Rad) : Node p 2 1 5 (n2_1_5 p) :=
  advance 2 1 5 (by decide)
    ((n1_1_5_ok p).input _) ((n2_0_5_ok p).input _) ((n2_1_4_ok p).input _)
    ((n0_1_5_ok p).input _) (unused rfl) ((n2_1_3_ok p).input _)
    ((n1_0_5_ok p).input _) ((n1_1_4_ok p).input _) ((n2_0_4_ok p).input _)

def n2_1_6 (p : Rad) : State :=
  recStep p 2 1 6 (n1_1_6 p) (n2_0_6 p) (n2_1_5 p) (n0_1_6 p) empty (n2_1_4 p) (n1_0_6 p) (n1_1_5 p) (n2_0_5 p)
theorem n2_1_6_ok (p : Rad) : Node p 2 1 6 (n2_1_6 p) :=
  advance 2 1 6 (by decide)
    ((n1_1_6_ok p).input _) ((n2_0_6_ok p).input _) ((n2_1_5_ok p).input _)
    ((n0_1_6_ok p).input _) (unused rfl) ((n2_1_4_ok p).input _)
    ((n1_0_6_ok p).input _) ((n1_1_5_ok p).input _) ((n2_0_5_ok p).input _)

def n2_1_7 (p : Rad) : State :=
  recStep p 2 1 7 (n1_1_7 p) (n2_0_7 p) (n2_1_6 p) (n0_1_7 p) empty (n2_1_5 p) (n1_0_7 p) (n1_1_6 p) (n2_0_6 p)
theorem n2_1_7_ok (p : Rad) : Node p 2 1 7 (n2_1_7 p) :=
  advance 2 1 7 (by decide)
    ((n1_1_7_ok p).input _) ((n2_0_7_ok p).input _) ((n2_1_6_ok p).input _)
    ((n0_1_7_ok p).input _) (unused rfl) ((n2_1_5_ok p).input _)
    ((n1_0_7_ok p).input _) ((n1_1_6_ok p).input _) ((n2_0_6_ok p).input _)

def n2_1_8 (p : Rad) : State :=
  recStep p 2 1 8 (n1_1_8 p) (n2_0_8 p) (n2_1_7 p) (n0_1_8 p) empty (n2_1_6 p) (n1_0_8 p) (n1_1_7 p) (n2_0_7 p)
theorem n2_1_8_ok (p : Rad) : Node p 2 1 8 (n2_1_8 p) :=
  advance 2 1 8 (by decide)
    ((n1_1_8_ok p).input _) ((n2_0_8_ok p).input _) ((n2_1_7_ok p).input _)
    ((n0_1_8_ok p).input _) (unused rfl) ((n2_1_6_ok p).input _)
    ((n1_0_8_ok p).input _) ((n1_1_7_ok p).input _) ((n2_0_7_ok p).input _)

def n2_2_0 (p : Rad) : State :=
  recStep p 2 2 0 (n1_2_0 p) (n2_1_0 p) empty (n0_2_0 p) (n2_0_0 p) empty (n1_1_0 p) empty empty
theorem n2_2_0_ok (p : Rad) : Node p 2 2 0 (n2_2_0 p) :=
  advance 2 2 0 (by decide)
    ((n1_2_0_ok p).input _) ((n2_1_0_ok p).input _) (unused rfl)
    ((n0_2_0_ok p).input _) ((n2_0_0_ok p).input _) (unused rfl)
    ((n1_1_0_ok p).input _) (unused rfl) (unused rfl)

def n2_2_1 (p : Rad) : State :=
  recStep p 2 2 1 (n1_2_1 p) (n2_1_1 p) (n2_2_0 p) (n0_2_1 p) (n2_0_1 p) empty (n1_1_1 p) (n1_2_0 p) (n2_1_0 p)
theorem n2_2_1_ok (p : Rad) : Node p 2 2 1 (n2_2_1 p) :=
  advance 2 2 1 (by decide)
    ((n1_2_1_ok p).input _) ((n2_1_1_ok p).input _) ((n2_2_0_ok p).input _)
    ((n0_2_1_ok p).input _) ((n2_0_1_ok p).input _) (unused rfl)
    ((n1_1_1_ok p).input _) ((n1_2_0_ok p).input _) ((n2_1_0_ok p).input _)

def n2_2_2 (p : Rad) : State :=
  recStep p 2 2 2 (n1_2_2 p) (n2_1_2 p) (n2_2_1 p) (n0_2_2 p) (n2_0_2 p) (n2_2_0 p) (n1_1_2 p) (n1_2_1 p) (n2_1_1 p)
theorem n2_2_2_ok (p : Rad) : Node p 2 2 2 (n2_2_2 p) :=
  advance 2 2 2 (by decide)
    ((n1_2_2_ok p).input _) ((n2_1_2_ok p).input _) ((n2_2_1_ok p).input _)
    ((n0_2_2_ok p).input _) ((n2_0_2_ok p).input _) ((n2_2_0_ok p).input _)
    ((n1_1_2_ok p).input _) ((n1_2_1_ok p).input _) ((n2_1_1_ok p).input _)

def n2_2_3 (p : Rad) : State :=
  recStep p 2 2 3 (n1_2_3 p) (n2_1_3 p) (n2_2_2 p) (n0_2_3 p) (n2_0_3 p) (n2_2_1 p) (n1_1_3 p) (n1_2_2 p) (n2_1_2 p)
theorem n2_2_3_ok (p : Rad) : Node p 2 2 3 (n2_2_3 p) :=
  advance 2 2 3 (by decide)
    ((n1_2_3_ok p).input _) ((n2_1_3_ok p).input _) ((n2_2_2_ok p).input _)
    ((n0_2_3_ok p).input _) ((n2_0_3_ok p).input _) ((n2_2_1_ok p).input _)
    ((n1_1_3_ok p).input _) ((n1_2_2_ok p).input _) ((n2_1_2_ok p).input _)

def n2_2_4 (p : Rad) : State :=
  recStep p 2 2 4 (n1_2_4 p) (n2_1_4 p) (n2_2_3 p) (n0_2_4 p) (n2_0_4 p) (n2_2_2 p) (n1_1_4 p) (n1_2_3 p) (n2_1_3 p)
theorem n2_2_4_ok (p : Rad) : Node p 2 2 4 (n2_2_4 p) :=
  advance 2 2 4 (by decide)
    ((n1_2_4_ok p).input _) ((n2_1_4_ok p).input _) ((n2_2_3_ok p).input _)
    ((n0_2_4_ok p).input _) ((n2_0_4_ok p).input _) ((n2_2_2_ok p).input _)
    ((n1_1_4_ok p).input _) ((n1_2_3_ok p).input _) ((n2_1_3_ok p).input _)

def n2_2_5 (p : Rad) : State :=
  recStep p 2 2 5 (n1_2_5 p) (n2_1_5 p) (n2_2_4 p) (n0_2_5 p) (n2_0_5 p) (n2_2_3 p) (n1_1_5 p) (n1_2_4 p) (n2_1_4 p)
theorem n2_2_5_ok (p : Rad) : Node p 2 2 5 (n2_2_5 p) :=
  advance 2 2 5 (by decide)
    ((n1_2_5_ok p).input _) ((n2_1_5_ok p).input _) ((n2_2_4_ok p).input _)
    ((n0_2_5_ok p).input _) ((n2_0_5_ok p).input _) ((n2_2_3_ok p).input _)
    ((n1_1_5_ok p).input _) ((n1_2_4_ok p).input _) ((n2_1_4_ok p).input _)

def n2_2_6 (p : Rad) : State :=
  recStep p 2 2 6 (n1_2_6 p) (n2_1_6 p) (n2_2_5 p) (n0_2_6 p) (n2_0_6 p) (n2_2_4 p) (n1_1_6 p) (n1_2_5 p) (n2_1_5 p)
theorem n2_2_6_ok (p : Rad) : Node p 2 2 6 (n2_2_6 p) :=
  advance 2 2 6 (by decide)
    ((n1_2_6_ok p).input _) ((n2_1_6_ok p).input _) ((n2_2_5_ok p).input _)
    ((n0_2_6_ok p).input _) ((n2_0_6_ok p).input _) ((n2_2_4_ok p).input _)
    ((n1_1_6_ok p).input _) ((n1_2_5_ok p).input _) ((n2_1_5_ok p).input _)

def n2_2_7 (p : Rad) : State :=
  recStep p 2 2 7 (n1_2_7 p) (n2_1_7 p) (n2_2_6 p) (n0_2_7 p) (n2_0_7 p) (n2_2_5 p) (n1_1_7 p) (n1_2_6 p) (n2_1_6 p)
theorem n2_2_7_ok (p : Rad) : Node p 2 2 7 (n2_2_7 p) :=
  advance 2 2 7 (by decide)
    ((n1_2_7_ok p).input _) ((n2_1_7_ok p).input _) ((n2_2_6_ok p).input _)
    ((n0_2_7_ok p).input _) ((n2_0_7_ok p).input _) ((n2_2_5_ok p).input _)
    ((n1_1_7_ok p).input _) ((n1_2_6_ok p).input _) ((n2_1_6_ok p).input _)

def n2_2_8 (p : Rad) : State :=
  recStep p 2 2 8 (n1_2_8 p) (n2_1_8 p) (n2_2_7 p) (n0_2_8 p) (n2_0_8 p) (n2_2_6 p) (n1_1_8 p) (n1_2_7 p) (n2_1_7 p)
theorem n2_2_8_ok (p : Rad) : Node p 2 2 8 (n2_2_8 p) :=
  advance 2 2 8 (by decide)
    ((n1_2_8_ok p).input _) ((n2_1_8_ok p).input _) ((n2_2_7_ok p).input _)
    ((n0_2_8_ok p).input _) ((n2_0_8_ok p).input _) ((n2_2_6_ok p).input _)
    ((n1_1_8_ok p).input _) ((n1_2_7_ok p).input _) ((n2_1_7_ok p).input _)

def n2_3_0 (p : Rad) : State :=
  recStep p 2 3 0 (n1_3_0 p) (n2_2_0 p) empty (n0_3_0 p) (n2_1_0 p) empty (n1_2_0 p) empty empty
theorem n2_3_0_ok (p : Rad) : Node p 2 3 0 (n2_3_0 p) :=
  advance 2 3 0 (by decide)
    ((n1_3_0_ok p).input _) ((n2_2_0_ok p).input _) (unused rfl)
    ((n0_3_0_ok p).input _) ((n2_1_0_ok p).input _) (unused rfl)
    ((n1_2_0_ok p).input _) (unused rfl) (unused rfl)

def n2_3_1 (p : Rad) : State :=
  recStep p 2 3 1 (n1_3_1 p) (n2_2_1 p) (n2_3_0 p) (n0_3_1 p) (n2_1_1 p) empty (n1_2_1 p) (n1_3_0 p) (n2_2_0 p)
theorem n2_3_1_ok (p : Rad) : Node p 2 3 1 (n2_3_1 p) :=
  advance 2 3 1 (by decide)
    ((n1_3_1_ok p).input _) ((n2_2_1_ok p).input _) ((n2_3_0_ok p).input _)
    ((n0_3_1_ok p).input _) ((n2_1_1_ok p).input _) (unused rfl)
    ((n1_2_1_ok p).input _) ((n1_3_0_ok p).input _) ((n2_2_0_ok p).input _)

def n2_3_2 (p : Rad) : State :=
  recStep p 2 3 2 (n1_3_2 p) (n2_2_2 p) (n2_3_1 p) (n0_3_2 p) (n2_1_2 p) (n2_3_0 p) (n1_2_2 p) (n1_3_1 p) (n2_2_1 p)
theorem n2_3_2_ok (p : Rad) : Node p 2 3 2 (n2_3_2 p) :=
  advance 2 3 2 (by decide)
    ((n1_3_2_ok p).input _) ((n2_2_2_ok p).input _) ((n2_3_1_ok p).input _)
    ((n0_3_2_ok p).input _) ((n2_1_2_ok p).input _) ((n2_3_0_ok p).input _)
    ((n1_2_2_ok p).input _) ((n1_3_1_ok p).input _) ((n2_2_1_ok p).input _)

def n2_3_3 (p : Rad) : State :=
  recStep p 2 3 3 (n1_3_3 p) (n2_2_3 p) (n2_3_2 p) (n0_3_3 p) (n2_1_3 p) (n2_3_1 p) (n1_2_3 p) (n1_3_2 p) (n2_2_2 p)
theorem n2_3_3_ok (p : Rad) : Node p 2 3 3 (n2_3_3 p) :=
  advance 2 3 3 (by decide)
    ((n1_3_3_ok p).input _) ((n2_2_3_ok p).input _) ((n2_3_2_ok p).input _)
    ((n0_3_3_ok p).input _) ((n2_1_3_ok p).input _) ((n2_3_1_ok p).input _)
    ((n1_2_3_ok p).input _) ((n1_3_2_ok p).input _) ((n2_2_2_ok p).input _)

def n2_3_4 (p : Rad) : State :=
  recStep p 2 3 4 (n1_3_4 p) (n2_2_4 p) (n2_3_3 p) (n0_3_4 p) (n2_1_4 p) (n2_3_2 p) (n1_2_4 p) (n1_3_3 p) (n2_2_3 p)
theorem n2_3_4_ok (p : Rad) : Node p 2 3 4 (n2_3_4 p) :=
  advance 2 3 4 (by decide)
    ((n1_3_4_ok p).input _) ((n2_2_4_ok p).input _) ((n2_3_3_ok p).input _)
    ((n0_3_4_ok p).input _) ((n2_1_4_ok p).input _) ((n2_3_2_ok p).input _)
    ((n1_2_4_ok p).input _) ((n1_3_3_ok p).input _) ((n2_2_3_ok p).input _)

def n2_3_5 (p : Rad) : State :=
  recStep p 2 3 5 (n1_3_5 p) (n2_2_5 p) (n2_3_4 p) (n0_3_5 p) (n2_1_5 p) (n2_3_3 p) (n1_2_5 p) (n1_3_4 p) (n2_2_4 p)
theorem n2_3_5_ok (p : Rad) : Node p 2 3 5 (n2_3_5 p) :=
  advance 2 3 5 (by decide)
    ((n1_3_5_ok p).input _) ((n2_2_5_ok p).input _) ((n2_3_4_ok p).input _)
    ((n0_3_5_ok p).input _) ((n2_1_5_ok p).input _) ((n2_3_3_ok p).input _)
    ((n1_2_5_ok p).input _) ((n1_3_4_ok p).input _) ((n2_2_4_ok p).input _)

def n2_3_6 (p : Rad) : State :=
  recStep p 2 3 6 (n1_3_6 p) (n2_2_6 p) (n2_3_5 p) (n0_3_6 p) (n2_1_6 p) (n2_3_4 p) (n1_2_6 p) (n1_3_5 p) (n2_2_5 p)
theorem n2_3_6_ok (p : Rad) : Node p 2 3 6 (n2_3_6 p) :=
  advance 2 3 6 (by decide)
    ((n1_3_6_ok p).input _) ((n2_2_6_ok p).input _) ((n2_3_5_ok p).input _)
    ((n0_3_6_ok p).input _) ((n2_1_6_ok p).input _) ((n2_3_4_ok p).input _)
    ((n1_2_6_ok p).input _) ((n1_3_5_ok p).input _) ((n2_2_5_ok p).input _)

def n2_4_0 (p : Rad) : State :=
  recStep p 2 4 0 (n1_4_0 p) (n2_3_0 p) empty (n0_4_0 p) (n2_2_0 p) empty (n1_3_0 p) empty empty
theorem n2_4_0_ok (p : Rad) : Node p 2 4 0 (n2_4_0 p) :=
  advance 2 4 0 (by decide)
    ((n1_4_0_ok p).input _) ((n2_3_0_ok p).input _) (unused rfl)
    ((n0_4_0_ok p).input _) ((n2_2_0_ok p).input _) (unused rfl)
    ((n1_3_0_ok p).input _) (unused rfl) (unused rfl)

def n2_4_1 (p : Rad) : State :=
  recStep p 2 4 1 (n1_4_1 p) (n2_3_1 p) (n2_4_0 p) (n0_4_1 p) (n2_2_1 p) empty (n1_3_1 p) (n1_4_0 p) (n2_3_0 p)
theorem n2_4_1_ok (p : Rad) : Node p 2 4 1 (n2_4_1 p) :=
  advance 2 4 1 (by decide)
    ((n1_4_1_ok p).input _) ((n2_3_1_ok p).input _) ((n2_4_0_ok p).input _)
    ((n0_4_1_ok p).input _) ((n2_2_1_ok p).input _) (unused rfl)
    ((n1_3_1_ok p).input _) ((n1_4_0_ok p).input _) ((n2_3_0_ok p).input _)

def n2_4_2 (p : Rad) : State :=
  recStep p 2 4 2 (n1_4_2 p) (n2_3_2 p) (n2_4_1 p) (n0_4_2 p) (n2_2_2 p) (n2_4_0 p) (n1_3_2 p) (n1_4_1 p) (n2_3_1 p)
theorem n2_4_2_ok (p : Rad) : Node p 2 4 2 (n2_4_2 p) :=
  advance 2 4 2 (by decide)
    ((n1_4_2_ok p).input _) ((n2_3_2_ok p).input _) ((n2_4_1_ok p).input _)
    ((n0_4_2_ok p).input _) ((n2_2_2_ok p).input _) ((n2_4_0_ok p).input _)
    ((n1_3_2_ok p).input _) ((n1_4_1_ok p).input _) ((n2_3_1_ok p).input _)

def n2_4_3 (p : Rad) : State :=
  recStep p 2 4 3 (n1_4_3 p) (n2_3_3 p) (n2_4_2 p) (n0_4_3 p) (n2_2_3 p) (n2_4_1 p) (n1_3_3 p) (n1_4_2 p) (n2_3_2 p)
theorem n2_4_3_ok (p : Rad) : Node p 2 4 3 (n2_4_3 p) :=
  advance 2 4 3 (by decide)
    ((n1_4_3_ok p).input _) ((n2_3_3_ok p).input _) ((n2_4_2_ok p).input _)
    ((n0_4_3_ok p).input _) ((n2_2_3_ok p).input _) ((n2_4_1_ok p).input _)
    ((n1_3_3_ok p).input _) ((n1_4_2_ok p).input _) ((n2_3_2_ok p).input _)

def n2_4_4 (p : Rad) : State :=
  recStep p 2 4 4 (n1_4_4 p) (n2_3_4 p) (n2_4_3 p) (n0_4_4 p) (n2_2_4 p) (n2_4_2 p) (n1_3_4 p) (n1_4_3 p) (n2_3_3 p)
theorem n2_4_4_ok (p : Rad) : Node p 2 4 4 (n2_4_4 p) :=
  advance 2 4 4 (by decide)
    ((n1_4_4_ok p).input _) ((n2_3_4_ok p).input _) ((n2_4_3_ok p).input _)
    ((n0_4_4_ok p).input _) ((n2_2_4_ok p).input _) ((n2_4_2_ok p).input _)
    ((n1_3_4_ok p).input _) ((n1_4_3_ok p).input _) ((n2_3_3_ok p).input _)

def n2_4_5 (p : Rad) : State :=
  recStep p 2 4 5 (n1_4_5 p) (n2_3_5 p) (n2_4_4 p) (n0_4_5 p) (n2_2_5 p) (n2_4_3 p) (n1_3_5 p) (n1_4_4 p) (n2_3_4 p)
theorem n2_4_5_ok (p : Rad) : Node p 2 4 5 (n2_4_5 p) :=
  advance 2 4 5 (by decide)
    ((n1_4_5_ok p).input _) ((n2_3_5_ok p).input _) ((n2_4_4_ok p).input _)
    ((n0_4_5_ok p).input _) ((n2_2_5_ok p).input _) ((n2_4_3_ok p).input _)
    ((n1_3_5_ok p).input _) ((n1_4_4_ok p).input _) ((n2_3_4_ok p).input _)

def n2_4_6 (p : Rad) : State :=
  recStep p 2 4 6 (n1_4_6 p) (n2_3_6 p) (n2_4_5 p) (n0_4_6 p) (n2_2_6 p) (n2_4_4 p) (n1_3_6 p) (n1_4_5 p) (n2_3_5 p)
theorem n2_4_6_ok (p : Rad) : Node p 2 4 6 (n2_4_6 p) :=
  advance 2 4 6 (by decide)
    ((n1_4_6_ok p).input _) ((n2_3_6_ok p).input _) ((n2_4_5_ok p).input _)
    ((n0_4_6_ok p).input _) ((n2_2_6_ok p).input _) ((n2_4_4_ok p).input _)
    ((n1_3_6_ok p).input _) ((n1_4_5_ok p).input _) ((n2_3_5_ok p).input _)

def n2_5_0 (p : Rad) : State :=
  recStep p 2 5 0 (n1_5_0 p) (n2_4_0 p) empty (n0_5_0 p) (n2_3_0 p) empty (n1_4_0 p) empty empty
theorem n2_5_0_ok (p : Rad) : Node p 2 5 0 (n2_5_0 p) :=
  advance 2 5 0 (by decide)
    ((n1_5_0_ok p).input _) ((n2_4_0_ok p).input _) (unused rfl)
    ((n0_5_0_ok p).input _) ((n2_3_0_ok p).input _) (unused rfl)
    ((n1_4_0_ok p).input _) (unused rfl) (unused rfl)

def n2_5_1 (p : Rad) : State :=
  recStep p 2 5 1 (n1_5_1 p) (n2_4_1 p) (n2_5_0 p) (n0_5_1 p) (n2_3_1 p) empty (n1_4_1 p) (n1_5_0 p) (n2_4_0 p)
theorem n2_5_1_ok (p : Rad) : Node p 2 5 1 (n2_5_1 p) :=
  advance 2 5 1 (by decide)
    ((n1_5_1_ok p).input _) ((n2_4_1_ok p).input _) ((n2_5_0_ok p).input _)
    ((n0_5_1_ok p).input _) ((n2_3_1_ok p).input _) (unused rfl)
    ((n1_4_1_ok p).input _) ((n1_5_0_ok p).input _) ((n2_4_0_ok p).input _)

def n2_5_2 (p : Rad) : State :=
  recStep p 2 5 2 (n1_5_2 p) (n2_4_2 p) (n2_5_1 p) (n0_5_2 p) (n2_3_2 p) (n2_5_0 p) (n1_4_2 p) (n1_5_1 p) (n2_4_1 p)
theorem n2_5_2_ok (p : Rad) : Node p 2 5 2 (n2_5_2 p) :=
  advance 2 5 2 (by decide)
    ((n1_5_2_ok p).input _) ((n2_4_2_ok p).input _) ((n2_5_1_ok p).input _)
    ((n0_5_2_ok p).input _) ((n2_3_2_ok p).input _) ((n2_5_0_ok p).input _)
    ((n1_4_2_ok p).input _) ((n1_5_1_ok p).input _) ((n2_4_1_ok p).input _)

def n2_5_3 (p : Rad) : State :=
  recStep p 2 5 3 (n1_5_3 p) (n2_4_3 p) (n2_5_2 p) (n0_5_3 p) (n2_3_3 p) (n2_5_1 p) (n1_4_3 p) (n1_5_2 p) (n2_4_2 p)
theorem n2_5_3_ok (p : Rad) : Node p 2 5 3 (n2_5_3 p) :=
  advance 2 5 3 (by decide)
    ((n1_5_3_ok p).input _) ((n2_4_3_ok p).input _) ((n2_5_2_ok p).input _)
    ((n0_5_3_ok p).input _) ((n2_3_3_ok p).input _) ((n2_5_1_ok p).input _)
    ((n1_4_3_ok p).input _) ((n1_5_2_ok p).input _) ((n2_4_2_ok p).input _)

def n2_5_4 (p : Rad) : State :=
  recStep p 2 5 4 (n1_5_4 p) (n2_4_4 p) (n2_5_3 p) (n0_5_4 p) (n2_3_4 p) (n2_5_2 p) (n1_4_4 p) (n1_5_3 p) (n2_4_3 p)
theorem n2_5_4_ok (p : Rad) : Node p 2 5 4 (n2_5_4 p) :=
  advance 2 5 4 (by decide)
    ((n1_5_4_ok p).input _) ((n2_4_4_ok p).input _) ((n2_5_3_ok p).input _)
    ((n0_5_4_ok p).input _) ((n2_3_4_ok p).input _) ((n2_5_2_ok p).input _)
    ((n1_4_4_ok p).input _) ((n1_5_3_ok p).input _) ((n2_4_3_ok p).input _)

def n2_6_0 (p : Rad) : State :=
  recStep p 2 6 0 (n1_6_0 p) (n2_5_0 p) empty (n0_6_0 p) (n2_4_0 p) empty (n1_5_0 p) empty empty
theorem n2_6_0_ok (p : Rad) : Node p 2 6 0 (n2_6_0 p) :=
  advance 2 6 0 (by decide)
    ((n1_6_0_ok p).input _) ((n2_5_0_ok p).input _) (unused rfl)
    ((n0_6_0_ok p).input _) ((n2_4_0_ok p).input _) (unused rfl)
    ((n1_5_0_ok p).input _) (unused rfl) (unused rfl)

def n2_6_1 (p : Rad) : State :=
  recStep p 2 6 1 (n1_6_1 p) (n2_5_1 p) (n2_6_0 p) (n0_6_1 p) (n2_4_1 p) empty (n1_5_1 p) (n1_6_0 p) (n2_5_0 p)
theorem n2_6_1_ok (p : Rad) : Node p 2 6 1 (n2_6_1 p) :=
  advance 2 6 1 (by decide)
    ((n1_6_1_ok p).input _) ((n2_5_1_ok p).input _) ((n2_6_0_ok p).input _)
    ((n0_6_1_ok p).input _) ((n2_4_1_ok p).input _) (unused rfl)
    ((n1_5_1_ok p).input _) ((n1_6_0_ok p).input _) ((n2_5_0_ok p).input _)

def n2_6_2 (p : Rad) : State :=
  recStep p 2 6 2 (n1_6_2 p) (n2_5_2 p) (n2_6_1 p) (n0_6_2 p) (n2_4_2 p) (n2_6_0 p) (n1_5_2 p) (n1_6_1 p) (n2_5_1 p)
theorem n2_6_2_ok (p : Rad) : Node p 2 6 2 (n2_6_2 p) :=
  advance 2 6 2 (by decide)
    ((n1_6_2_ok p).input _) ((n2_5_2_ok p).input _) ((n2_6_1_ok p).input _)
    ((n0_6_2_ok p).input _) ((n2_4_2_ok p).input _) ((n2_6_0_ok p).input _)
    ((n1_5_2_ok p).input _) ((n1_6_1_ok p).input _) ((n2_5_1_ok p).input _)

def n2_6_3 (p : Rad) : State :=
  recStep p 2 6 3 (n1_6_3 p) (n2_5_3 p) (n2_6_2 p) (n0_6_3 p) (n2_4_3 p) (n2_6_1 p) (n1_5_3 p) (n1_6_2 p) (n2_5_2 p)
theorem n2_6_3_ok (p : Rad) : Node p 2 6 3 (n2_6_3 p) :=
  advance 2 6 3 (by decide)
    ((n1_6_3_ok p).input _) ((n2_5_3_ok p).input _) ((n2_6_2_ok p).input _)
    ((n0_6_3_ok p).input _) ((n2_4_3_ok p).input _) ((n2_6_1_ok p).input _)
    ((n1_5_3_ok p).input _) ((n1_6_2_ok p).input _) ((n2_5_2_ok p).input _)

def n2_6_4 (p : Rad) : State :=
  recStep p 2 6 4 (n1_6_4 p) (n2_5_4 p) (n2_6_3 p) (n0_6_4 p) (n2_4_4 p) (n2_6_2 p) (n1_5_4 p) (n1_6_3 p) (n2_5_3 p)
theorem n2_6_4_ok (p : Rad) : Node p 2 6 4 (n2_6_4 p) :=
  advance 2 6 4 (by decide)
    ((n1_6_4_ok p).input _) ((n2_5_4_ok p).input _) ((n2_6_3_ok p).input _)
    ((n0_6_4_ok p).input _) ((n2_4_4_ok p).input _) ((n2_6_2_ok p).input _)
    ((n1_5_4_ok p).input _) ((n1_6_3_ok p).input _) ((n2_5_3_ok p).input _)

def n2_7_0 (p : Rad) : State :=
  recStep p 2 7 0 (n1_7_0 p) (n2_6_0 p) empty (n0_7_0 p) (n2_5_0 p) empty (n1_6_0 p) empty empty
theorem n2_7_0_ok (p : Rad) : Node p 2 7 0 (n2_7_0 p) :=
  advance 2 7 0 (by decide)
    ((n1_7_0_ok p).input _) ((n2_6_0_ok p).input _) (unused rfl)
    ((n0_7_0_ok p).input _) ((n2_5_0_ok p).input _) (unused rfl)
    ((n1_6_0_ok p).input _) (unused rfl) (unused rfl)

def n2_7_1 (p : Rad) : State :=
  recStep p 2 7 1 (n1_7_1 p) (n2_6_1 p) (n2_7_0 p) (n0_7_1 p) (n2_5_1 p) empty (n1_6_1 p) (n1_7_0 p) (n2_6_0 p)
theorem n2_7_1_ok (p : Rad) : Node p 2 7 1 (n2_7_1 p) :=
  advance 2 7 1 (by decide)
    ((n1_7_1_ok p).input _) ((n2_6_1_ok p).input _) ((n2_7_0_ok p).input _)
    ((n0_7_1_ok p).input _) ((n2_5_1_ok p).input _) (unused rfl)
    ((n1_6_1_ok p).input _) ((n1_7_0_ok p).input _) ((n2_6_0_ok p).input _)

def n2_7_2 (p : Rad) : State :=
  recStep p 2 7 2 (n1_7_2 p) (n2_6_2 p) (n2_7_1 p) (n0_7_2 p) (n2_5_2 p) (n2_7_0 p) (n1_6_2 p) (n1_7_1 p) (n2_6_1 p)
theorem n2_7_2_ok (p : Rad) : Node p 2 7 2 (n2_7_2 p) :=
  advance 2 7 2 (by decide)
    ((n1_7_2_ok p).input _) ((n2_6_2_ok p).input _) ((n2_7_1_ok p).input _)
    ((n0_7_2_ok p).input _) ((n2_5_2_ok p).input _) ((n2_7_0_ok p).input _)
    ((n1_6_2_ok p).input _) ((n1_7_1_ok p).input _) ((n2_6_1_ok p).input _)

def n2_8_0 (p : Rad) : State :=
  recStep p 2 8 0 (n1_8_0 p) (n2_7_0 p) empty (n0_8_0 p) (n2_6_0 p) empty (n1_7_0 p) empty empty
theorem n2_8_0_ok (p : Rad) : Node p 2 8 0 (n2_8_0 p) :=
  advance 2 8 0 (by decide)
    ((n1_8_0_ok p).input _) ((n2_7_0_ok p).input _) (unused rfl)
    ((n0_8_0_ok p).input _) ((n2_6_0_ok p).input _) (unused rfl)
    ((n1_7_0_ok p).input _) (unused rfl) (unused rfl)

def n2_8_1 (p : Rad) : State :=
  recStep p 2 8 1 (n1_8_1 p) (n2_7_1 p) (n2_8_0 p) (n0_8_1 p) (n2_6_1 p) empty (n1_7_1 p) (n1_8_0 p) (n2_7_0 p)
theorem n2_8_1_ok (p : Rad) : Node p 2 8 1 (n2_8_1 p) :=
  advance 2 8 1 (by decide)
    ((n1_8_1_ok p).input _) ((n2_7_1_ok p).input _) ((n2_8_0_ok p).input _)
    ((n0_8_1_ok p).input _) ((n2_6_1_ok p).input _) (unused rfl)
    ((n1_7_1_ok p).input _) ((n1_8_0_ok p).input _) ((n2_7_0_ok p).input _)

def n2_8_2 (p : Rad) : State :=
  recStep p 2 8 2 (n1_8_2 p) (n2_7_2 p) (n2_8_1 p) (n0_8_2 p) (n2_6_2 p) (n2_8_0 p) (n1_7_2 p) (n1_8_1 p) (n2_7_1 p)
theorem n2_8_2_ok (p : Rad) : Node p 2 8 2 (n2_8_2 p) :=
  advance 2 8 2 (by decide)
    ((n1_8_2_ok p).input _) ((n2_7_2_ok p).input _) ((n2_8_1_ok p).input _)
    ((n0_8_2_ok p).input _) ((n2_6_2_ok p).input _) ((n2_8_0_ok p).input _)
    ((n1_7_2_ok p).input _) ((n1_8_1_ok p).input _) ((n2_7_1_ok p).input _)

def n2_9_0 (p : Rad) : State :=
  recStep p 2 9 0 (n1_9_0 p) (n2_8_0 p) empty (n0_9_0 p) (n2_7_0 p) empty (n1_8_0 p) empty empty
theorem n2_9_0_ok (p : Rad) : Node p 2 9 0 (n2_9_0 p) :=
  advance 2 9 0 (by decide)
    ((n1_9_0_ok p).input _) ((n2_8_0_ok p).input _) (unused rfl)
    ((n0_9_0_ok p).input _) ((n2_7_0_ok p).input _) (unused rfl)
    ((n1_8_0_ok p).input _) (unused rfl) (unused rfl)

def n2_10_0 (p : Rad) : State :=
  recStep p 2 10 0 (n1_10_0 p) (n2_9_0 p) empty (n0_10_0 p) (n2_8_0 p) empty (n1_9_0 p) empty empty
theorem n2_10_0_ok (p : Rad) : Node p 2 10 0 (n2_10_0 p) :=
  advance 2 10 0 (by decide)
    ((n1_10_0_ok p).input _) ((n2_9_0_ok p).input _) (unused rfl)
    ((n0_10_0_ok p).input _) ((n2_8_0_ok p).input _) (unused rfl)
    ((n1_9_0_ok p).input _) (unused rfl) (unused rfl)

def n3_0_0 (p : Rad) : State :=
  recStep p 3 0 0 (n2_0_0 p) empty empty (n1_0_0 p) empty empty empty empty empty
theorem n3_0_0_ok (p : Rad) : Node p 3 0 0 (n3_0_0 p) :=
  advance 3 0 0 (by decide)
    ((n2_0_0_ok p).input _) (unused rfl) (unused rfl)
    ((n1_0_0_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n3_0_1 (p : Rad) : State :=
  recStep p 3 0 1 (n2_0_1 p) empty (n3_0_0 p) (n1_0_1 p) empty empty empty (n2_0_0 p) empty
theorem n3_0_1_ok (p : Rad) : Node p 3 0 1 (n3_0_1 p) :=
  advance 3 0 1 (by decide)
    ((n2_0_1_ok p).input _) (unused rfl) ((n3_0_0_ok p).input _)
    ((n1_0_1_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) ((n2_0_0_ok p).input _) (unused rfl)

def n3_0_2 (p : Rad) : State :=
  recStep p 3 0 2 (n2_0_2 p) empty (n3_0_1 p) (n1_0_2 p) empty (n3_0_0 p) empty (n2_0_1 p) empty
theorem n3_0_2_ok (p : Rad) : Node p 3 0 2 (n3_0_2 p) :=
  advance 3 0 2 (by decide)
    ((n2_0_2_ok p).input _) (unused rfl) ((n3_0_1_ok p).input _)
    ((n1_0_2_ok p).input _) (unused rfl) ((n3_0_0_ok p).input _)
    (unused rfl) ((n2_0_1_ok p).input _) (unused rfl)

def n3_0_3 (p : Rad) : State :=
  recStep p 3 0 3 (n2_0_3 p) empty (n3_0_2 p) (n1_0_3 p) empty (n3_0_1 p) empty (n2_0_2 p) empty
theorem n3_0_3_ok (p : Rad) : Node p 3 0 3 (n3_0_3 p) :=
  advance 3 0 3 (by decide)
    ((n2_0_3_ok p).input _) (unused rfl) ((n3_0_2_ok p).input _)
    ((n1_0_3_ok p).input _) (unused rfl) ((n3_0_1_ok p).input _)
    (unused rfl) ((n2_0_2_ok p).input _) (unused rfl)

def n3_0_4 (p : Rad) : State :=
  recStep p 3 0 4 (n2_0_4 p) empty (n3_0_3 p) (n1_0_4 p) empty (n3_0_2 p) empty (n2_0_3 p) empty
theorem n3_0_4_ok (p : Rad) : Node p 3 0 4 (n3_0_4 p) :=
  advance 3 0 4 (by decide)
    ((n2_0_4_ok p).input _) (unused rfl) ((n3_0_3_ok p).input _)
    ((n1_0_4_ok p).input _) (unused rfl) ((n3_0_2_ok p).input _)
    (unused rfl) ((n2_0_3_ok p).input _) (unused rfl)

def n3_0_5 (p : Rad) : State :=
  recStep p 3 0 5 (n2_0_5 p) empty (n3_0_4 p) (n1_0_5 p) empty (n3_0_3 p) empty (n2_0_4 p) empty
theorem n3_0_5_ok (p : Rad) : Node p 3 0 5 (n3_0_5 p) :=
  advance 3 0 5 (by decide)
    ((n2_0_5_ok p).input _) (unused rfl) ((n3_0_4_ok p).input _)
    ((n1_0_5_ok p).input _) (unused rfl) ((n3_0_3_ok p).input _)
    (unused rfl) ((n2_0_4_ok p).input _) (unused rfl)

def n3_0_6 (p : Rad) : State :=
  recStep p 3 0 6 (n2_0_6 p) empty (n3_0_5 p) (n1_0_6 p) empty (n3_0_4 p) empty (n2_0_5 p) empty
theorem n3_0_6_ok (p : Rad) : Node p 3 0 6 (n3_0_6 p) :=
  advance 3 0 6 (by decide)
    ((n2_0_6_ok p).input _) (unused rfl) ((n3_0_5_ok p).input _)
    ((n1_0_6_ok p).input _) (unused rfl) ((n3_0_4_ok p).input _)
    (unused rfl) ((n2_0_5_ok p).input _) (unused rfl)

def n3_0_7 (p : Rad) : State :=
  recStep p 3 0 7 (n2_0_7 p) empty (n3_0_6 p) (n1_0_7 p) empty (n3_0_5 p) empty (n2_0_6 p) empty
theorem n3_0_7_ok (p : Rad) : Node p 3 0 7 (n3_0_7 p) :=
  advance 3 0 7 (by decide)
    ((n2_0_7_ok p).input _) (unused rfl) ((n3_0_6_ok p).input _)
    ((n1_0_7_ok p).input _) (unused rfl) ((n3_0_5_ok p).input _)
    (unused rfl) ((n2_0_6_ok p).input _) (unused rfl)

def n3_1_0 (p : Rad) : State :=
  recStep p 3 1 0 (n2_1_0 p) (n3_0_0 p) empty (n1_1_0 p) empty empty (n2_0_0 p) empty empty
theorem n3_1_0_ok (p : Rad) : Node p 3 1 0 (n3_1_0 p) :=
  advance 3 1 0 (by decide)
    ((n2_1_0_ok p).input _) ((n3_0_0_ok p).input _) (unused rfl)
    ((n1_1_0_ok p).input _) (unused rfl) (unused rfl)
    ((n2_0_0_ok p).input _) (unused rfl) (unused rfl)

def n3_1_1 (p : Rad) : State :=
  recStep p 3 1 1 (n2_1_1 p) (n3_0_1 p) (n3_1_0 p) (n1_1_1 p) empty empty (n2_0_1 p) (n2_1_0 p) (n3_0_0 p)
theorem n3_1_1_ok (p : Rad) : Node p 3 1 1 (n3_1_1 p) :=
  advance 3 1 1 (by decide)
    ((n2_1_1_ok p).input _) ((n3_0_1_ok p).input _) ((n3_1_0_ok p).input _)
    ((n1_1_1_ok p).input _) (unused rfl) (unused rfl)
    ((n2_0_1_ok p).input _) ((n2_1_0_ok p).input _) ((n3_0_0_ok p).input _)

def n3_1_2 (p : Rad) : State :=
  recStep p 3 1 2 (n2_1_2 p) (n3_0_2 p) (n3_1_1 p) (n1_1_2 p) empty (n3_1_0 p) (n2_0_2 p) (n2_1_1 p) (n3_0_1 p)
theorem n3_1_2_ok (p : Rad) : Node p 3 1 2 (n3_1_2 p) :=
  advance 3 1 2 (by decide)
    ((n2_1_2_ok p).input _) ((n3_0_2_ok p).input _) ((n3_1_1_ok p).input _)
    ((n1_1_2_ok p).input _) (unused rfl) ((n3_1_0_ok p).input _)
    ((n2_0_2_ok p).input _) ((n2_1_1_ok p).input _) ((n3_0_1_ok p).input _)

def n3_1_3 (p : Rad) : State :=
  recStep p 3 1 3 (n2_1_3 p) (n3_0_3 p) (n3_1_2 p) (n1_1_3 p) empty (n3_1_1 p) (n2_0_3 p) (n2_1_2 p) (n3_0_2 p)
theorem n3_1_3_ok (p : Rad) : Node p 3 1 3 (n3_1_3 p) :=
  advance 3 1 3 (by decide)
    ((n2_1_3_ok p).input _) ((n3_0_3_ok p).input _) ((n3_1_2_ok p).input _)
    ((n1_1_3_ok p).input _) (unused rfl) ((n3_1_1_ok p).input _)
    ((n2_0_3_ok p).input _) ((n2_1_2_ok p).input _) ((n3_0_2_ok p).input _)

def n3_1_4 (p : Rad) : State :=
  recStep p 3 1 4 (n2_1_4 p) (n3_0_4 p) (n3_1_3 p) (n1_1_4 p) empty (n3_1_2 p) (n2_0_4 p) (n2_1_3 p) (n3_0_3 p)
theorem n3_1_4_ok (p : Rad) : Node p 3 1 4 (n3_1_4 p) :=
  advance 3 1 4 (by decide)
    ((n2_1_4_ok p).input _) ((n3_0_4_ok p).input _) ((n3_1_3_ok p).input _)
    ((n1_1_4_ok p).input _) (unused rfl) ((n3_1_2_ok p).input _)
    ((n2_0_4_ok p).input _) ((n2_1_3_ok p).input _) ((n3_0_3_ok p).input _)

def n3_1_5 (p : Rad) : State :=
  recStep p 3 1 5 (n2_1_5 p) (n3_0_5 p) (n3_1_4 p) (n1_1_5 p) empty (n3_1_3 p) (n2_0_5 p) (n2_1_4 p) (n3_0_4 p)
theorem n3_1_5_ok (p : Rad) : Node p 3 1 5 (n3_1_5 p) :=
  advance 3 1 5 (by decide)
    ((n2_1_5_ok p).input _) ((n3_0_5_ok p).input _) ((n3_1_4_ok p).input _)
    ((n1_1_5_ok p).input _) (unused rfl) ((n3_1_3_ok p).input _)
    ((n2_0_5_ok p).input _) ((n2_1_4_ok p).input _) ((n3_0_4_ok p).input _)

def n3_1_6 (p : Rad) : State :=
  recStep p 3 1 6 (n2_1_6 p) (n3_0_6 p) (n3_1_5 p) (n1_1_6 p) empty (n3_1_4 p) (n2_0_6 p) (n2_1_5 p) (n3_0_5 p)
theorem n3_1_6_ok (p : Rad) : Node p 3 1 6 (n3_1_6 p) :=
  advance 3 1 6 (by decide)
    ((n2_1_6_ok p).input _) ((n3_0_6_ok p).input _) ((n3_1_5_ok p).input _)
    ((n1_1_6_ok p).input _) (unused rfl) ((n3_1_4_ok p).input _)
    ((n2_0_6_ok p).input _) ((n2_1_5_ok p).input _) ((n3_0_5_ok p).input _)

def n3_1_7 (p : Rad) : State :=
  recStep p 3 1 7 (n2_1_7 p) (n3_0_7 p) (n3_1_6 p) (n1_1_7 p) empty (n3_1_5 p) (n2_0_7 p) (n2_1_6 p) (n3_0_6 p)
theorem n3_1_7_ok (p : Rad) : Node p 3 1 7 (n3_1_7 p) :=
  advance 3 1 7 (by decide)
    ((n2_1_7_ok p).input _) ((n3_0_7_ok p).input _) ((n3_1_6_ok p).input _)
    ((n1_1_7_ok p).input _) (unused rfl) ((n3_1_5_ok p).input _)
    ((n2_0_7_ok p).input _) ((n2_1_6_ok p).input _) ((n3_0_6_ok p).input _)

def n3_2_0 (p : Rad) : State :=
  recStep p 3 2 0 (n2_2_0 p) (n3_1_0 p) empty (n1_2_0 p) (n3_0_0 p) empty (n2_1_0 p) empty empty
theorem n3_2_0_ok (p : Rad) : Node p 3 2 0 (n3_2_0 p) :=
  advance 3 2 0 (by decide)
    ((n2_2_0_ok p).input _) ((n3_1_0_ok p).input _) (unused rfl)
    ((n1_2_0_ok p).input _) ((n3_0_0_ok p).input _) (unused rfl)
    ((n2_1_0_ok p).input _) (unused rfl) (unused rfl)

def n3_2_1 (p : Rad) : State :=
  recStep p 3 2 1 (n2_2_1 p) (n3_1_1 p) (n3_2_0 p) (n1_2_1 p) (n3_0_1 p) empty (n2_1_1 p) (n2_2_0 p) (n3_1_0 p)
theorem n3_2_1_ok (p : Rad) : Node p 3 2 1 (n3_2_1 p) :=
  advance 3 2 1 (by decide)
    ((n2_2_1_ok p).input _) ((n3_1_1_ok p).input _) ((n3_2_0_ok p).input _)
    ((n1_2_1_ok p).input _) ((n3_0_1_ok p).input _) (unused rfl)
    ((n2_1_1_ok p).input _) ((n2_2_0_ok p).input _) ((n3_1_0_ok p).input _)

def n3_2_2 (p : Rad) : State :=
  recStep p 3 2 2 (n2_2_2 p) (n3_1_2 p) (n3_2_1 p) (n1_2_2 p) (n3_0_2 p) (n3_2_0 p) (n2_1_2 p) (n2_2_1 p) (n3_1_1 p)
theorem n3_2_2_ok (p : Rad) : Node p 3 2 2 (n3_2_2 p) :=
  advance 3 2 2 (by decide)
    ((n2_2_2_ok p).input _) ((n3_1_2_ok p).input _) ((n3_2_1_ok p).input _)
    ((n1_2_2_ok p).input _) ((n3_0_2_ok p).input _) ((n3_2_0_ok p).input _)
    ((n2_1_2_ok p).input _) ((n2_2_1_ok p).input _) ((n3_1_1_ok p).input _)

def n3_2_3 (p : Rad) : State :=
  recStep p 3 2 3 (n2_2_3 p) (n3_1_3 p) (n3_2_2 p) (n1_2_3 p) (n3_0_3 p) (n3_2_1 p) (n2_1_3 p) (n2_2_2 p) (n3_1_2 p)
theorem n3_2_3_ok (p : Rad) : Node p 3 2 3 (n3_2_3 p) :=
  advance 3 2 3 (by decide)
    ((n2_2_3_ok p).input _) ((n3_1_3_ok p).input _) ((n3_2_2_ok p).input _)
    ((n1_2_3_ok p).input _) ((n3_0_3_ok p).input _) ((n3_2_1_ok p).input _)
    ((n2_1_3_ok p).input _) ((n2_2_2_ok p).input _) ((n3_1_2_ok p).input _)

def n3_2_4 (p : Rad) : State :=
  recStep p 3 2 4 (n2_2_4 p) (n3_1_4 p) (n3_2_3 p) (n1_2_4 p) (n3_0_4 p) (n3_2_2 p) (n2_1_4 p) (n2_2_3 p) (n3_1_3 p)
theorem n3_2_4_ok (p : Rad) : Node p 3 2 4 (n3_2_4 p) :=
  advance 3 2 4 (by decide)
    ((n2_2_4_ok p).input _) ((n3_1_4_ok p).input _) ((n3_2_3_ok p).input _)
    ((n1_2_4_ok p).input _) ((n3_0_4_ok p).input _) ((n3_2_2_ok p).input _)
    ((n2_1_4_ok p).input _) ((n2_2_3_ok p).input _) ((n3_1_3_ok p).input _)

def n3_2_5 (p : Rad) : State :=
  recStep p 3 2 5 (n2_2_5 p) (n3_1_5 p) (n3_2_4 p) (n1_2_5 p) (n3_0_5 p) (n3_2_3 p) (n2_1_5 p) (n2_2_4 p) (n3_1_4 p)
theorem n3_2_5_ok (p : Rad) : Node p 3 2 5 (n3_2_5 p) :=
  advance 3 2 5 (by decide)
    ((n2_2_5_ok p).input _) ((n3_1_5_ok p).input _) ((n3_2_4_ok p).input _)
    ((n1_2_5_ok p).input _) ((n3_0_5_ok p).input _) ((n3_2_3_ok p).input _)
    ((n2_1_5_ok p).input _) ((n2_2_4_ok p).input _) ((n3_1_4_ok p).input _)

def n3_3_0 (p : Rad) : State :=
  recStep p 3 3 0 (n2_3_0 p) (n3_2_0 p) empty (n1_3_0 p) (n3_1_0 p) empty (n2_2_0 p) empty empty
theorem n3_3_0_ok (p : Rad) : Node p 3 3 0 (n3_3_0 p) :=
  advance 3 3 0 (by decide)
    ((n2_3_0_ok p).input _) ((n3_2_0_ok p).input _) (unused rfl)
    ((n1_3_0_ok p).input _) ((n3_1_0_ok p).input _) (unused rfl)
    ((n2_2_0_ok p).input _) (unused rfl) (unused rfl)

def n3_3_1 (p : Rad) : State :=
  recStep p 3 3 1 (n2_3_1 p) (n3_2_1 p) (n3_3_0 p) (n1_3_1 p) (n3_1_1 p) empty (n2_2_1 p) (n2_3_0 p) (n3_2_0 p)
theorem n3_3_1_ok (p : Rad) : Node p 3 3 1 (n3_3_1 p) :=
  advance 3 3 1 (by decide)
    ((n2_3_1_ok p).input _) ((n3_2_1_ok p).input _) ((n3_3_0_ok p).input _)
    ((n1_3_1_ok p).input _) ((n3_1_1_ok p).input _) (unused rfl)
    ((n2_2_1_ok p).input _) ((n2_3_0_ok p).input _) ((n3_2_0_ok p).input _)

def n3_3_2 (p : Rad) : State :=
  recStep p 3 3 2 (n2_3_2 p) (n3_2_2 p) (n3_3_1 p) (n1_3_2 p) (n3_1_2 p) (n3_3_0 p) (n2_2_2 p) (n2_3_1 p) (n3_2_1 p)
theorem n3_3_2_ok (p : Rad) : Node p 3 3 2 (n3_3_2 p) :=
  advance 3 3 2 (by decide)
    ((n2_3_2_ok p).input _) ((n3_2_2_ok p).input _) ((n3_3_1_ok p).input _)
    ((n1_3_2_ok p).input _) ((n3_1_2_ok p).input _) ((n3_3_0_ok p).input _)
    ((n2_2_2_ok p).input _) ((n2_3_1_ok p).input _) ((n3_2_1_ok p).input _)

def n3_3_3 (p : Rad) : State :=
  recStep p 3 3 3 (n2_3_3 p) (n3_2_3 p) (n3_3_2 p) (n1_3_3 p) (n3_1_3 p) (n3_3_1 p) (n2_2_3 p) (n2_3_2 p) (n3_2_2 p)
theorem n3_3_3_ok (p : Rad) : Node p 3 3 3 (n3_3_3 p) :=
  advance 3 3 3 (by decide)
    ((n2_3_3_ok p).input _) ((n3_2_3_ok p).input _) ((n3_3_2_ok p).input _)
    ((n1_3_3_ok p).input _) ((n3_1_3_ok p).input _) ((n3_3_1_ok p).input _)
    ((n2_2_3_ok p).input _) ((n2_3_2_ok p).input _) ((n3_2_2_ok p).input _)

def n3_3_4 (p : Rad) : State :=
  recStep p 3 3 4 (n2_3_4 p) (n3_2_4 p) (n3_3_3 p) (n1_3_4 p) (n3_1_4 p) (n3_3_2 p) (n2_2_4 p) (n2_3_3 p) (n3_2_3 p)
theorem n3_3_4_ok (p : Rad) : Node p 3 3 4 (n3_3_4 p) :=
  advance 3 3 4 (by decide)
    ((n2_3_4_ok p).input _) ((n3_2_4_ok p).input _) ((n3_3_3_ok p).input _)
    ((n1_3_4_ok p).input _) ((n3_1_4_ok p).input _) ((n3_3_2_ok p).input _)
    ((n2_2_4_ok p).input _) ((n2_3_3_ok p).input _) ((n3_2_3_ok p).input _)

def n3_3_5 (p : Rad) : State :=
  recStep p 3 3 5 (n2_3_5 p) (n3_2_5 p) (n3_3_4 p) (n1_3_5 p) (n3_1_5 p) (n3_3_3 p) (n2_2_5 p) (n2_3_4 p) (n3_2_4 p)
theorem n3_3_5_ok (p : Rad) : Node p 3 3 5 (n3_3_5 p) :=
  advance 3 3 5 (by decide)
    ((n2_3_5_ok p).input _) ((n3_2_5_ok p).input _) ((n3_3_4_ok p).input _)
    ((n1_3_5_ok p).input _) ((n3_1_5_ok p).input _) ((n3_3_3_ok p).input _)
    ((n2_2_5_ok p).input _) ((n2_3_4_ok p).input _) ((n3_2_4_ok p).input _)

def n3_4_0 (p : Rad) : State :=
  recStep p 3 4 0 (n2_4_0 p) (n3_3_0 p) empty (n1_4_0 p) (n3_2_0 p) empty (n2_3_0 p) empty empty
theorem n3_4_0_ok (p : Rad) : Node p 3 4 0 (n3_4_0 p) :=
  advance 3 4 0 (by decide)
    ((n2_4_0_ok p).input _) ((n3_3_0_ok p).input _) (unused rfl)
    ((n1_4_0_ok p).input _) ((n3_2_0_ok p).input _) (unused rfl)
    ((n2_3_0_ok p).input _) (unused rfl) (unused rfl)

def n3_4_1 (p : Rad) : State :=
  recStep p 3 4 1 (n2_4_1 p) (n3_3_1 p) (n3_4_0 p) (n1_4_1 p) (n3_2_1 p) empty (n2_3_1 p) (n2_4_0 p) (n3_3_0 p)
theorem n3_4_1_ok (p : Rad) : Node p 3 4 1 (n3_4_1 p) :=
  advance 3 4 1 (by decide)
    ((n2_4_1_ok p).input _) ((n3_3_1_ok p).input _) ((n3_4_0_ok p).input _)
    ((n1_4_1_ok p).input _) ((n3_2_1_ok p).input _) (unused rfl)
    ((n2_3_1_ok p).input _) ((n2_4_0_ok p).input _) ((n3_3_0_ok p).input _)

def n3_4_2 (p : Rad) : State :=
  recStep p 3 4 2 (n2_4_2 p) (n3_3_2 p) (n3_4_1 p) (n1_4_2 p) (n3_2_2 p) (n3_4_0 p) (n2_3_2 p) (n2_4_1 p) (n3_3_1 p)
theorem n3_4_2_ok (p : Rad) : Node p 3 4 2 (n3_4_2 p) :=
  advance 3 4 2 (by decide)
    ((n2_4_2_ok p).input _) ((n3_3_2_ok p).input _) ((n3_4_1_ok p).input _)
    ((n1_4_2_ok p).input _) ((n3_2_2_ok p).input _) ((n3_4_0_ok p).input _)
    ((n2_3_2_ok p).input _) ((n2_4_1_ok p).input _) ((n3_3_1_ok p).input _)

def n3_4_3 (p : Rad) : State :=
  recStep p 3 4 3 (n2_4_3 p) (n3_3_3 p) (n3_4_2 p) (n1_4_3 p) (n3_2_3 p) (n3_4_1 p) (n2_3_3 p) (n2_4_2 p) (n3_3_2 p)
theorem n3_4_3_ok (p : Rad) : Node p 3 4 3 (n3_4_3 p) :=
  advance 3 4 3 (by decide)
    ((n2_4_3_ok p).input _) ((n3_3_3_ok p).input _) ((n3_4_2_ok p).input _)
    ((n1_4_3_ok p).input _) ((n3_2_3_ok p).input _) ((n3_4_1_ok p).input _)
    ((n2_3_3_ok p).input _) ((n2_4_2_ok p).input _) ((n3_3_2_ok p).input _)

def n3_5_0 (p : Rad) : State :=
  recStep p 3 5 0 (n2_5_0 p) (n3_4_0 p) empty (n1_5_0 p) (n3_3_0 p) empty (n2_4_0 p) empty empty
theorem n3_5_0_ok (p : Rad) : Node p 3 5 0 (n3_5_0 p) :=
  advance 3 5 0 (by decide)
    ((n2_5_0_ok p).input _) ((n3_4_0_ok p).input _) (unused rfl)
    ((n1_5_0_ok p).input _) ((n3_3_0_ok p).input _) (unused rfl)
    ((n2_4_0_ok p).input _) (unused rfl) (unused rfl)

def n3_5_1 (p : Rad) : State :=
  recStep p 3 5 1 (n2_5_1 p) (n3_4_1 p) (n3_5_0 p) (n1_5_1 p) (n3_3_1 p) empty (n2_4_1 p) (n2_5_0 p) (n3_4_0 p)
theorem n3_5_1_ok (p : Rad) : Node p 3 5 1 (n3_5_1 p) :=
  advance 3 5 1 (by decide)
    ((n2_5_1_ok p).input _) ((n3_4_1_ok p).input _) ((n3_5_0_ok p).input _)
    ((n1_5_1_ok p).input _) ((n3_3_1_ok p).input _) (unused rfl)
    ((n2_4_1_ok p).input _) ((n2_5_0_ok p).input _) ((n3_4_0_ok p).input _)

def n3_5_2 (p : Rad) : State :=
  recStep p 3 5 2 (n2_5_2 p) (n3_4_2 p) (n3_5_1 p) (n1_5_2 p) (n3_3_2 p) (n3_5_0 p) (n2_4_2 p) (n2_5_1 p) (n3_4_1 p)
theorem n3_5_2_ok (p : Rad) : Node p 3 5 2 (n3_5_2 p) :=
  advance 3 5 2 (by decide)
    ((n2_5_2_ok p).input _) ((n3_4_2_ok p).input _) ((n3_5_1_ok p).input _)
    ((n1_5_2_ok p).input _) ((n3_3_2_ok p).input _) ((n3_5_0_ok p).input _)
    ((n2_4_2_ok p).input _) ((n2_5_1_ok p).input _) ((n3_4_1_ok p).input _)

def n3_5_3 (p : Rad) : State :=
  recStep p 3 5 3 (n2_5_3 p) (n3_4_3 p) (n3_5_2 p) (n1_5_3 p) (n3_3_3 p) (n3_5_1 p) (n2_4_3 p) (n2_5_2 p) (n3_4_2 p)
theorem n3_5_3_ok (p : Rad) : Node p 3 5 3 (n3_5_3 p) :=
  advance 3 5 3 (by decide)
    ((n2_5_3_ok p).input _) ((n3_4_3_ok p).input _) ((n3_5_2_ok p).input _)
    ((n1_5_3_ok p).input _) ((n3_3_3_ok p).input _) ((n3_5_1_ok p).input _)
    ((n2_4_3_ok p).input _) ((n2_5_2_ok p).input _) ((n3_4_2_ok p).input _)

def n3_6_0 (p : Rad) : State :=
  recStep p 3 6 0 (n2_6_0 p) (n3_5_0 p) empty (n1_6_0 p) (n3_4_0 p) empty (n2_5_0 p) empty empty
theorem n3_6_0_ok (p : Rad) : Node p 3 6 0 (n3_6_0 p) :=
  advance 3 6 0 (by decide)
    ((n2_6_0_ok p).input _) ((n3_5_0_ok p).input _) (unused rfl)
    ((n1_6_0_ok p).input _) ((n3_4_0_ok p).input _) (unused rfl)
    ((n2_5_0_ok p).input _) (unused rfl) (unused rfl)

def n3_6_1 (p : Rad) : State :=
  recStep p 3 6 1 (n2_6_1 p) (n3_5_1 p) (n3_6_0 p) (n1_6_1 p) (n3_4_1 p) empty (n2_5_1 p) (n2_6_0 p) (n3_5_0 p)
theorem n3_6_1_ok (p : Rad) : Node p 3 6 1 (n3_6_1 p) :=
  advance 3 6 1 (by decide)
    ((n2_6_1_ok p).input _) ((n3_5_1_ok p).input _) ((n3_6_0_ok p).input _)
    ((n1_6_1_ok p).input _) ((n3_4_1_ok p).input _) (unused rfl)
    ((n2_5_1_ok p).input _) ((n2_6_0_ok p).input _) ((n3_5_0_ok p).input _)

def n3_7_0 (p : Rad) : State :=
  recStep p 3 7 0 (n2_7_0 p) (n3_6_0 p) empty (n1_7_0 p) (n3_5_0 p) empty (n2_6_0 p) empty empty
theorem n3_7_0_ok (p : Rad) : Node p 3 7 0 (n3_7_0 p) :=
  advance 3 7 0 (by decide)
    ((n2_7_0_ok p).input _) ((n3_6_0_ok p).input _) (unused rfl)
    ((n1_7_0_ok p).input _) ((n3_5_0_ok p).input _) (unused rfl)
    ((n2_6_0_ok p).input _) (unused rfl) (unused rfl)

def n3_7_1 (p : Rad) : State :=
  recStep p 3 7 1 (n2_7_1 p) (n3_6_1 p) (n3_7_0 p) (n1_7_1 p) (n3_5_1 p) empty (n2_6_1 p) (n2_7_0 p) (n3_6_0 p)
theorem n3_7_1_ok (p : Rad) : Node p 3 7 1 (n3_7_1 p) :=
  advance 3 7 1 (by decide)
    ((n2_7_1_ok p).input _) ((n3_6_1_ok p).input _) ((n3_7_0_ok p).input _)
    ((n1_7_1_ok p).input _) ((n3_5_1_ok p).input _) (unused rfl)
    ((n2_6_1_ok p).input _) ((n2_7_0_ok p).input _) ((n3_6_0_ok p).input _)

def n4_0_0 (p : Rad) : State :=
  recStep p 4 0 0 (n3_0_0 p) empty empty (n2_0_0 p) empty empty empty empty empty
theorem n4_0_0_ok (p : Rad) : Node p 4 0 0 (n4_0_0 p) :=
  advance 4 0 0 (by decide)
    ((n3_0_0_ok p).input _) (unused rfl) (unused rfl)
    ((n2_0_0_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n4_0_1 (p : Rad) : State :=
  recStep p 4 0 1 (n3_0_1 p) empty (n4_0_0 p) (n2_0_1 p) empty empty empty (n3_0_0 p) empty
theorem n4_0_1_ok (p : Rad) : Node p 4 0 1 (n4_0_1 p) :=
  advance 4 0 1 (by decide)
    ((n3_0_1_ok p).input _) (unused rfl) ((n4_0_0_ok p).input _)
    ((n2_0_1_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) ((n3_0_0_ok p).input _) (unused rfl)

def n4_0_2 (p : Rad) : State :=
  recStep p 4 0 2 (n3_0_2 p) empty (n4_0_1 p) (n2_0_2 p) empty (n4_0_0 p) empty (n3_0_1 p) empty
theorem n4_0_2_ok (p : Rad) : Node p 4 0 2 (n4_0_2 p) :=
  advance 4 0 2 (by decide)
    ((n3_0_2_ok p).input _) (unused rfl) ((n4_0_1_ok p).input _)
    ((n2_0_2_ok p).input _) (unused rfl) ((n4_0_0_ok p).input _)
    (unused rfl) ((n3_0_1_ok p).input _) (unused rfl)

def n4_0_3 (p : Rad) : State :=
  recStep p 4 0 3 (n3_0_3 p) empty (n4_0_2 p) (n2_0_3 p) empty (n4_0_1 p) empty (n3_0_2 p) empty
theorem n4_0_3_ok (p : Rad) : Node p 4 0 3 (n4_0_3 p) :=
  advance 4 0 3 (by decide)
    ((n3_0_3_ok p).input _) (unused rfl) ((n4_0_2_ok p).input _)
    ((n2_0_3_ok p).input _) (unused rfl) ((n4_0_1_ok p).input _)
    (unused rfl) ((n3_0_2_ok p).input _) (unused rfl)

def n4_0_4 (p : Rad) : State :=
  recStep p 4 0 4 (n3_0_4 p) empty (n4_0_3 p) (n2_0_4 p) empty (n4_0_2 p) empty (n3_0_3 p) empty
theorem n4_0_4_ok (p : Rad) : Node p 4 0 4 (n4_0_4 p) :=
  advance 4 0 4 (by decide)
    ((n3_0_4_ok p).input _) (unused rfl) ((n4_0_3_ok p).input _)
    ((n2_0_4_ok p).input _) (unused rfl) ((n4_0_2_ok p).input _)
    (unused rfl) ((n3_0_3_ok p).input _) (unused rfl)

def n4_0_5 (p : Rad) : State :=
  recStep p 4 0 5 (n3_0_5 p) empty (n4_0_4 p) (n2_0_5 p) empty (n4_0_3 p) empty (n3_0_4 p) empty
theorem n4_0_5_ok (p : Rad) : Node p 4 0 5 (n4_0_5 p) :=
  advance 4 0 5 (by decide)
    ((n3_0_5_ok p).input _) (unused rfl) ((n4_0_4_ok p).input _)
    ((n2_0_5_ok p).input _) (unused rfl) ((n4_0_3_ok p).input _)
    (unused rfl) ((n3_0_4_ok p).input _) (unused rfl)

def n4_0_6 (p : Rad) : State :=
  recStep p 4 0 6 (n3_0_6 p) empty (n4_0_5 p) (n2_0_6 p) empty (n4_0_4 p) empty (n3_0_5 p) empty
theorem n4_0_6_ok (p : Rad) : Node p 4 0 6 (n4_0_6 p) :=
  advance 4 0 6 (by decide)
    ((n3_0_6_ok p).input _) (unused rfl) ((n4_0_5_ok p).input _)
    ((n2_0_6_ok p).input _) (unused rfl) ((n4_0_4_ok p).input _)
    (unused rfl) ((n3_0_5_ok p).input _) (unused rfl)

def n4_1_0 (p : Rad) : State :=
  recStep p 4 1 0 (n3_1_0 p) (n4_0_0 p) empty (n2_1_0 p) empty empty (n3_0_0 p) empty empty
theorem n4_1_0_ok (p : Rad) : Node p 4 1 0 (n4_1_0 p) :=
  advance 4 1 0 (by decide)
    ((n3_1_0_ok p).input _) ((n4_0_0_ok p).input _) (unused rfl)
    ((n2_1_0_ok p).input _) (unused rfl) (unused rfl)
    ((n3_0_0_ok p).input _) (unused rfl) (unused rfl)

def n4_1_1 (p : Rad) : State :=
  recStep p 4 1 1 (n3_1_1 p) (n4_0_1 p) (n4_1_0 p) (n2_1_1 p) empty empty (n3_0_1 p) (n3_1_0 p) (n4_0_0 p)
theorem n4_1_1_ok (p : Rad) : Node p 4 1 1 (n4_1_1 p) :=
  advance 4 1 1 (by decide)
    ((n3_1_1_ok p).input _) ((n4_0_1_ok p).input _) ((n4_1_0_ok p).input _)
    ((n2_1_1_ok p).input _) (unused rfl) (unused rfl)
    ((n3_0_1_ok p).input _) ((n3_1_0_ok p).input _) ((n4_0_0_ok p).input _)

def n4_1_2 (p : Rad) : State :=
  recStep p 4 1 2 (n3_1_2 p) (n4_0_2 p) (n4_1_1 p) (n2_1_2 p) empty (n4_1_0 p) (n3_0_2 p) (n3_1_1 p) (n4_0_1 p)
theorem n4_1_2_ok (p : Rad) : Node p 4 1 2 (n4_1_2 p) :=
  advance 4 1 2 (by decide)
    ((n3_1_2_ok p).input _) ((n4_0_2_ok p).input _) ((n4_1_1_ok p).input _)
    ((n2_1_2_ok p).input _) (unused rfl) ((n4_1_0_ok p).input _)
    ((n3_0_2_ok p).input _) ((n3_1_1_ok p).input _) ((n4_0_1_ok p).input _)

def n4_1_3 (p : Rad) : State :=
  recStep p 4 1 3 (n3_1_3 p) (n4_0_3 p) (n4_1_2 p) (n2_1_3 p) empty (n4_1_1 p) (n3_0_3 p) (n3_1_2 p) (n4_0_2 p)
theorem n4_1_3_ok (p : Rad) : Node p 4 1 3 (n4_1_3 p) :=
  advance 4 1 3 (by decide)
    ((n3_1_3_ok p).input _) ((n4_0_3_ok p).input _) ((n4_1_2_ok p).input _)
    ((n2_1_3_ok p).input _) (unused rfl) ((n4_1_1_ok p).input _)
    ((n3_0_3_ok p).input _) ((n3_1_2_ok p).input _) ((n4_0_2_ok p).input _)

def n4_1_4 (p : Rad) : State :=
  recStep p 4 1 4 (n3_1_4 p) (n4_0_4 p) (n4_1_3 p) (n2_1_4 p) empty (n4_1_2 p) (n3_0_4 p) (n3_1_3 p) (n4_0_3 p)
theorem n4_1_4_ok (p : Rad) : Node p 4 1 4 (n4_1_4 p) :=
  advance 4 1 4 (by decide)
    ((n3_1_4_ok p).input _) ((n4_0_4_ok p).input _) ((n4_1_3_ok p).input _)
    ((n2_1_4_ok p).input _) (unused rfl) ((n4_1_2_ok p).input _)
    ((n3_0_4_ok p).input _) ((n3_1_3_ok p).input _) ((n4_0_3_ok p).input _)

def n4_2_0 (p : Rad) : State :=
  recStep p 4 2 0 (n3_2_0 p) (n4_1_0 p) empty (n2_2_0 p) (n4_0_0 p) empty (n3_1_0 p) empty empty
theorem n4_2_0_ok (p : Rad) : Node p 4 2 0 (n4_2_0 p) :=
  advance 4 2 0 (by decide)
    ((n3_2_0_ok p).input _) ((n4_1_0_ok p).input _) (unused rfl)
    ((n2_2_0_ok p).input _) ((n4_0_0_ok p).input _) (unused rfl)
    ((n3_1_0_ok p).input _) (unused rfl) (unused rfl)

def n4_2_1 (p : Rad) : State :=
  recStep p 4 2 1 (n3_2_1 p) (n4_1_1 p) (n4_2_0 p) (n2_2_1 p) (n4_0_1 p) empty (n3_1_1 p) (n3_2_0 p) (n4_1_0 p)
theorem n4_2_1_ok (p : Rad) : Node p 4 2 1 (n4_2_1 p) :=
  advance 4 2 1 (by decide)
    ((n3_2_1_ok p).input _) ((n4_1_1_ok p).input _) ((n4_2_0_ok p).input _)
    ((n2_2_1_ok p).input _) ((n4_0_1_ok p).input _) (unused rfl)
    ((n3_1_1_ok p).input _) ((n3_2_0_ok p).input _) ((n4_1_0_ok p).input _)

def n4_2_2 (p : Rad) : State :=
  recStep p 4 2 2 (n3_2_2 p) (n4_1_2 p) (n4_2_1 p) (n2_2_2 p) (n4_0_2 p) (n4_2_0 p) (n3_1_2 p) (n3_2_1 p) (n4_1_1 p)
theorem n4_2_2_ok (p : Rad) : Node p 4 2 2 (n4_2_2 p) :=
  advance 4 2 2 (by decide)
    ((n3_2_2_ok p).input _) ((n4_1_2_ok p).input _) ((n4_2_1_ok p).input _)
    ((n2_2_2_ok p).input _) ((n4_0_2_ok p).input _) ((n4_2_0_ok p).input _)
    ((n3_1_2_ok p).input _) ((n3_2_1_ok p).input _) ((n4_1_1_ok p).input _)

def n4_2_3 (p : Rad) : State :=
  recStep p 4 2 3 (n3_2_3 p) (n4_1_3 p) (n4_2_2 p) (n2_2_3 p) (n4_0_3 p) (n4_2_1 p) (n3_1_3 p) (n3_2_2 p) (n4_1_2 p)
theorem n4_2_3_ok (p : Rad) : Node p 4 2 3 (n4_2_3 p) :=
  advance 4 2 3 (by decide)
    ((n3_2_3_ok p).input _) ((n4_1_3_ok p).input _) ((n4_2_2_ok p).input _)
    ((n2_2_3_ok p).input _) ((n4_0_3_ok p).input _) ((n4_2_1_ok p).input _)
    ((n3_1_3_ok p).input _) ((n3_2_2_ok p).input _) ((n4_1_2_ok p).input _)

def n4_2_4 (p : Rad) : State :=
  recStep p 4 2 4 (n3_2_4 p) (n4_1_4 p) (n4_2_3 p) (n2_2_4 p) (n4_0_4 p) (n4_2_2 p) (n3_1_4 p) (n3_2_3 p) (n4_1_3 p)
theorem n4_2_4_ok (p : Rad) : Node p 4 2 4 (n4_2_4 p) :=
  advance 4 2 4 (by decide)
    ((n3_2_4_ok p).input _) ((n4_1_4_ok p).input _) ((n4_2_3_ok p).input _)
    ((n2_2_4_ok p).input _) ((n4_0_4_ok p).input _) ((n4_2_2_ok p).input _)
    ((n3_1_4_ok p).input _) ((n3_2_3_ok p).input _) ((n4_1_3_ok p).input _)

def n4_3_0 (p : Rad) : State :=
  recStep p 4 3 0 (n3_3_0 p) (n4_2_0 p) empty (n2_3_0 p) (n4_1_0 p) empty (n3_2_0 p) empty empty
theorem n4_3_0_ok (p : Rad) : Node p 4 3 0 (n4_3_0 p) :=
  advance 4 3 0 (by decide)
    ((n3_3_0_ok p).input _) ((n4_2_0_ok p).input _) (unused rfl)
    ((n2_3_0_ok p).input _) ((n4_1_0_ok p).input _) (unused rfl)
    ((n3_2_0_ok p).input _) (unused rfl) (unused rfl)

def n4_3_1 (p : Rad) : State :=
  recStep p 4 3 1 (n3_3_1 p) (n4_2_1 p) (n4_3_0 p) (n2_3_1 p) (n4_1_1 p) empty (n3_2_1 p) (n3_3_0 p) (n4_2_0 p)
theorem n4_3_1_ok (p : Rad) : Node p 4 3 1 (n4_3_1 p) :=
  advance 4 3 1 (by decide)
    ((n3_3_1_ok p).input _) ((n4_2_1_ok p).input _) ((n4_3_0_ok p).input _)
    ((n2_3_1_ok p).input _) ((n4_1_1_ok p).input _) (unused rfl)
    ((n3_2_1_ok p).input _) ((n3_3_0_ok p).input _) ((n4_2_0_ok p).input _)

def n4_3_2 (p : Rad) : State :=
  recStep p 4 3 2 (n3_3_2 p) (n4_2_2 p) (n4_3_1 p) (n2_3_2 p) (n4_1_2 p) (n4_3_0 p) (n3_2_2 p) (n3_3_1 p) (n4_2_1 p)
theorem n4_3_2_ok (p : Rad) : Node p 4 3 2 (n4_3_2 p) :=
  advance 4 3 2 (by decide)
    ((n3_3_2_ok p).input _) ((n4_2_2_ok p).input _) ((n4_3_1_ok p).input _)
    ((n2_3_2_ok p).input _) ((n4_1_2_ok p).input _) ((n4_3_0_ok p).input _)
    ((n3_2_2_ok p).input _) ((n3_3_1_ok p).input _) ((n4_2_1_ok p).input _)

def n4_4_0 (p : Rad) : State :=
  recStep p 4 4 0 (n3_4_0 p) (n4_3_0 p) empty (n2_4_0 p) (n4_2_0 p) empty (n3_3_0 p) empty empty
theorem n4_4_0_ok (p : Rad) : Node p 4 4 0 (n4_4_0 p) :=
  advance 4 4 0 (by decide)
    ((n3_4_0_ok p).input _) ((n4_3_0_ok p).input _) (unused rfl)
    ((n2_4_0_ok p).input _) ((n4_2_0_ok p).input _) (unused rfl)
    ((n3_3_0_ok p).input _) (unused rfl) (unused rfl)

def n4_4_1 (p : Rad) : State :=
  recStep p 4 4 1 (n3_4_1 p) (n4_3_1 p) (n4_4_0 p) (n2_4_1 p) (n4_2_1 p) empty (n3_3_1 p) (n3_4_0 p) (n4_3_0 p)
theorem n4_4_1_ok (p : Rad) : Node p 4 4 1 (n4_4_1 p) :=
  advance 4 4 1 (by decide)
    ((n3_4_1_ok p).input _) ((n4_3_1_ok p).input _) ((n4_4_0_ok p).input _)
    ((n2_4_1_ok p).input _) ((n4_2_1_ok p).input _) (unused rfl)
    ((n3_3_1_ok p).input _) ((n3_4_0_ok p).input _) ((n4_3_0_ok p).input _)

def n4_4_2 (p : Rad) : State :=
  recStep p 4 4 2 (n3_4_2 p) (n4_3_2 p) (n4_4_1 p) (n2_4_2 p) (n4_2_2 p) (n4_4_0 p) (n3_3_2 p) (n3_4_1 p) (n4_3_1 p)
theorem n4_4_2_ok (p : Rad) : Node p 4 4 2 (n4_4_2 p) :=
  advance 4 4 2 (by decide)
    ((n3_4_2_ok p).input _) ((n4_3_2_ok p).input _) ((n4_4_1_ok p).input _)
    ((n2_4_2_ok p).input _) ((n4_2_2_ok p).input _) ((n4_4_0_ok p).input _)
    ((n3_3_2_ok p).input _) ((n3_4_1_ok p).input _) ((n4_3_1_ok p).input _)

def n4_5_0 (p : Rad) : State :=
  recStep p 4 5 0 (n3_5_0 p) (n4_4_0 p) empty (n2_5_0 p) (n4_3_0 p) empty (n3_4_0 p) empty empty
theorem n4_5_0_ok (p : Rad) : Node p 4 5 0 (n4_5_0 p) :=
  advance 4 5 0 (by decide)
    ((n3_5_0_ok p).input _) ((n4_4_0_ok p).input _) (unused rfl)
    ((n2_5_0_ok p).input _) ((n4_3_0_ok p).input _) (unused rfl)
    ((n3_4_0_ok p).input _) (unused rfl) (unused rfl)

def n4_6_0 (p : Rad) : State :=
  recStep p 4 6 0 (n3_6_0 p) (n4_5_0 p) empty (n2_6_0 p) (n4_4_0 p) empty (n3_5_0 p) empty empty
theorem n4_6_0_ok (p : Rad) : Node p 4 6 0 (n4_6_0 p) :=
  advance 4 6 0 (by decide)
    ((n3_6_0_ok p).input _) ((n4_5_0_ok p).input _) (unused rfl)
    ((n2_6_0_ok p).input _) ((n4_4_0_ok p).input _) (unused rfl)
    ((n3_5_0_ok p).input _) (unused rfl) (unused rfl)

def n5_0_0 (p : Rad) : State :=
  recStep p 5 0 0 (n4_0_0 p) empty empty (n3_0_0 p) empty empty empty empty empty
theorem n5_0_0_ok (p : Rad) : Node p 5 0 0 (n5_0_0 p) :=
  advance 5 0 0 (by decide)
    ((n4_0_0_ok p).input _) (unused rfl) (unused rfl)
    ((n3_0_0_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n5_0_1 (p : Rad) : State :=
  recStep p 5 0 1 (n4_0_1 p) empty (n5_0_0 p) (n3_0_1 p) empty empty empty (n4_0_0 p) empty
theorem n5_0_1_ok (p : Rad) : Node p 5 0 1 (n5_0_1 p) :=
  advance 5 0 1 (by decide)
    ((n4_0_1_ok p).input _) (unused rfl) ((n5_0_0_ok p).input _)
    ((n3_0_1_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) ((n4_0_0_ok p).input _) (unused rfl)

def n5_0_2 (p : Rad) : State :=
  recStep p 5 0 2 (n4_0_2 p) empty (n5_0_1 p) (n3_0_2 p) empty (n5_0_0 p) empty (n4_0_1 p) empty
theorem n5_0_2_ok (p : Rad) : Node p 5 0 2 (n5_0_2 p) :=
  advance 5 0 2 (by decide)
    ((n4_0_2_ok p).input _) (unused rfl) ((n5_0_1_ok p).input _)
    ((n3_0_2_ok p).input _) (unused rfl) ((n5_0_0_ok p).input _)
    (unused rfl) ((n4_0_1_ok p).input _) (unused rfl)

def n5_0_3 (p : Rad) : State :=
  recStep p 5 0 3 (n4_0_3 p) empty (n5_0_2 p) (n3_0_3 p) empty (n5_0_1 p) empty (n4_0_2 p) empty
theorem n5_0_3_ok (p : Rad) : Node p 5 0 3 (n5_0_3 p) :=
  advance 5 0 3 (by decide)
    ((n4_0_3_ok p).input _) (unused rfl) ((n5_0_2_ok p).input _)
    ((n3_0_3_ok p).input _) (unused rfl) ((n5_0_1_ok p).input _)
    (unused rfl) ((n4_0_2_ok p).input _) (unused rfl)

def n5_1_0 (p : Rad) : State :=
  recStep p 5 1 0 (n4_1_0 p) (n5_0_0 p) empty (n3_1_0 p) empty empty (n4_0_0 p) empty empty
theorem n5_1_0_ok (p : Rad) : Node p 5 1 0 (n5_1_0 p) :=
  advance 5 1 0 (by decide)
    ((n4_1_0_ok p).input _) ((n5_0_0_ok p).input _) (unused rfl)
    ((n3_1_0_ok p).input _) (unused rfl) (unused rfl)
    ((n4_0_0_ok p).input _) (unused rfl) (unused rfl)

def n5_1_1 (p : Rad) : State :=
  recStep p 5 1 1 (n4_1_1 p) (n5_0_1 p) (n5_1_0 p) (n3_1_1 p) empty empty (n4_0_1 p) (n4_1_0 p) (n5_0_0 p)
theorem n5_1_1_ok (p : Rad) : Node p 5 1 1 (n5_1_1 p) :=
  advance 5 1 1 (by decide)
    ((n4_1_1_ok p).input _) ((n5_0_1_ok p).input _) ((n5_1_0_ok p).input _)
    ((n3_1_1_ok p).input _) (unused rfl) (unused rfl)
    ((n4_0_1_ok p).input _) ((n4_1_0_ok p).input _) ((n5_0_0_ok p).input _)

def n5_1_2 (p : Rad) : State :=
  recStep p 5 1 2 (n4_1_2 p) (n5_0_2 p) (n5_1_1 p) (n3_1_2 p) empty (n5_1_0 p) (n4_0_2 p) (n4_1_1 p) (n5_0_1 p)
theorem n5_1_2_ok (p : Rad) : Node p 5 1 2 (n5_1_2 p) :=
  advance 5 1 2 (by decide)
    ((n4_1_2_ok p).input _) ((n5_0_2_ok p).input _) ((n5_1_1_ok p).input _)
    ((n3_1_2_ok p).input _) (unused rfl) ((n5_1_0_ok p).input _)
    ((n4_0_2_ok p).input _) ((n4_1_1_ok p).input _) ((n5_0_1_ok p).input _)

def n5_1_3 (p : Rad) : State :=
  recStep p 5 1 3 (n4_1_3 p) (n5_0_3 p) (n5_1_2 p) (n3_1_3 p) empty (n5_1_1 p) (n4_0_3 p) (n4_1_2 p) (n5_0_2 p)
theorem n5_1_3_ok (p : Rad) : Node p 5 1 3 (n5_1_3 p) :=
  advance 5 1 3 (by decide)
    ((n4_1_3_ok p).input _) ((n5_0_3_ok p).input _) ((n5_1_2_ok p).input _)
    ((n3_1_3_ok p).input _) (unused rfl) ((n5_1_1_ok p).input _)
    ((n4_0_3_ok p).input _) ((n4_1_2_ok p).input _) ((n5_0_2_ok p).input _)

def n5_2_0 (p : Rad) : State :=
  recStep p 5 2 0 (n4_2_0 p) (n5_1_0 p) empty (n3_2_0 p) (n5_0_0 p) empty (n4_1_0 p) empty empty
theorem n5_2_0_ok (p : Rad) : Node p 5 2 0 (n5_2_0 p) :=
  advance 5 2 0 (by decide)
    ((n4_2_0_ok p).input _) ((n5_1_0_ok p).input _) (unused rfl)
    ((n3_2_0_ok p).input _) ((n5_0_0_ok p).input _) (unused rfl)
    ((n4_1_0_ok p).input _) (unused rfl) (unused rfl)

def n5_2_1 (p : Rad) : State :=
  recStep p 5 2 1 (n4_2_1 p) (n5_1_1 p) (n5_2_0 p) (n3_2_1 p) (n5_0_1 p) empty (n4_1_1 p) (n4_2_0 p) (n5_1_0 p)
theorem n5_2_1_ok (p : Rad) : Node p 5 2 1 (n5_2_1 p) :=
  advance 5 2 1 (by decide)
    ((n4_2_1_ok p).input _) ((n5_1_1_ok p).input _) ((n5_2_0_ok p).input _)
    ((n3_2_1_ok p).input _) ((n5_0_1_ok p).input _) (unused rfl)
    ((n4_1_1_ok p).input _) ((n4_2_0_ok p).input _) ((n5_1_0_ok p).input _)

def n5_3_0 (p : Rad) : State :=
  recStep p 5 3 0 (n4_3_0 p) (n5_2_0 p) empty (n3_3_0 p) (n5_1_0 p) empty (n4_2_0 p) empty empty
theorem n5_3_0_ok (p : Rad) : Node p 5 3 0 (n5_3_0 p) :=
  advance 5 3 0 (by decide)
    ((n4_3_0_ok p).input _) ((n5_2_0_ok p).input _) (unused rfl)
    ((n3_3_0_ok p).input _) ((n5_1_0_ok p).input _) (unused rfl)
    ((n4_2_0_ok p).input _) (unused rfl) (unused rfl)

def n5_3_1 (p : Rad) : State :=
  recStep p 5 3 1 (n4_3_1 p) (n5_2_1 p) (n5_3_0 p) (n3_3_1 p) (n5_1_1 p) empty (n4_2_1 p) (n4_3_0 p) (n5_2_0 p)
theorem n5_3_1_ok (p : Rad) : Node p 5 3 1 (n5_3_1 p) :=
  advance 5 3 1 (by decide)
    ((n4_3_1_ok p).input _) ((n5_2_1_ok p).input _) ((n5_3_0_ok p).input _)
    ((n3_3_1_ok p).input _) ((n5_1_1_ok p).input _) (unused rfl)
    ((n4_2_1_ok p).input _) ((n4_3_0_ok p).input _) ((n5_2_0_ok p).input _)

def n6_0_0 (p : Rad) : State :=
  recStep p 6 0 0 (n5_0_0 p) empty empty (n4_0_0 p) empty empty empty empty empty
theorem n6_0_0_ok (p : Rad) : Node p 6 0 0 (n6_0_0 p) :=
  advance 6 0 0 (by decide)
    ((n5_0_0_ok p).input _) (unused rfl) (unused rfl)
    ((n4_0_0_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) (unused rfl) (unused rfl)

def n6_0_1 (p : Rad) : State :=
  recStep p 6 0 1 (n5_0_1 p) empty (n6_0_0 p) (n4_0_1 p) empty empty empty (n5_0_0 p) empty
theorem n6_0_1_ok (p : Rad) : Node p 6 0 1 (n6_0_1 p) :=
  advance 6 0 1 (by decide)
    ((n5_0_1_ok p).input _) (unused rfl) ((n6_0_0_ok p).input _)
    ((n4_0_1_ok p).input _) (unused rfl) (unused rfl)
    (unused rfl) ((n5_0_0_ok p).input _) (unused rfl)

def n6_0_2 (p : Rad) : State :=
  recStep p 6 0 2 (n5_0_2 p) empty (n6_0_1 p) (n4_0_2 p) empty (n6_0_0 p) empty (n5_0_1 p) empty
theorem n6_0_2_ok (p : Rad) : Node p 6 0 2 (n6_0_2 p) :=
  advance 6 0 2 (by decide)
    ((n5_0_2_ok p).input _) (unused rfl) ((n6_0_1_ok p).input _)
    ((n4_0_2_ok p).input _) (unused rfl) ((n6_0_0_ok p).input _)
    (unused rfl) ((n5_0_1_ok p).input _) (unused rfl)

def n6_1_0 (p : Rad) : State :=
  recStep p 6 1 0 (n5_1_0 p) (n6_0_0 p) empty (n4_1_0 p) empty empty (n5_0_0 p) empty empty
theorem n6_1_0_ok (p : Rad) : Node p 6 1 0 (n6_1_0 p) :=
  advance 6 1 0 (by decide)
    ((n5_1_0_ok p).input _) ((n6_0_0_ok p).input _) (unused rfl)
    ((n4_1_0_ok p).input _) (unused rfl) (unused rfl)
    ((n5_0_0_ok p).input _) (unused rfl) (unused rfl)

def n6_2_0 (p : Rad) : State :=
  recStep p 6 2 0 (n5_2_0 p) (n6_1_0 p) empty (n4_2_0 p) (n6_0_0 p) empty (n5_1_0 p) empty empty
theorem n6_2_0_ok (p : Rad) : Node p 6 2 0 (n6_2_0 p) :=
  advance 6 2 0 (by decide)
    ((n5_2_0_ok p).input _) ((n6_1_0_ok p).input _) (unused rfl)
    ((n4_2_0_ok p).input _) ((n6_0_0_ok p).input _) (unused rfl)
    ((n5_1_0_ok p).input _) (unused rfl) (unused rfl)

#print axioms n2_6_4_ok
end D4.Spin.Digits.Nodes
