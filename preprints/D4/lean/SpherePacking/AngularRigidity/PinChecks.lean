import PinRows

/-! # Exact finite checks for the tangent identity.
Paper: the tangent inequality, `pair:tangent`. -/
namespace D4.Pin.Finite
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem length_two : ∀ i : I, dot i i = 2 := by decide +kernel
theorem distinct : ∀ i j : I, dot i j = 2 → i = j := by decide +kernel
theorem reverse_anti : ∀ i : I, anti (anti i) = i := by decide +kernel
theorem edge_ok : ∀ i : I, ∀ h : H, near i h = i ∨ dot i (near i h) = 1 := by
  decide +kernel
theorem reverse_ok : ∀ i : I, ∀ h : H, near (near i h) (back i h) = i ∧
    back (near i h) (back i h) = h := by
  decide +kernel

theorem even_sum : ∀ i : I, (coord i 0 + coord i 1 + coord i 2 + coord i 3) % 2 = 0 := by
  decide +kernel

theorem row0 : ∀ j : I, BlockOK 0 j := by decide +kernel
theorem row1 : ∀ j : I, BlockOK 1 j := by decide +kernel
theorem row2 : ∀ j : I, BlockOK 2 j := by decide +kernel
theorem row3 : ∀ j : I, BlockOK 3 j := by decide +kernel
theorem row4 : ∀ j : I, BlockOK 4 j := by decide +kernel
theorem row5 : ∀ j : I, BlockOK 5 j := by decide +kernel
theorem row6 : ∀ j : I, BlockOK 6 j := by decide +kernel
theorem row7 : ∀ j : I, BlockOK 7 j := by decide +kernel
theorem row8 : ∀ j : I, BlockOK 8 j := by decide +kernel
theorem row9 : ∀ j : I, BlockOK 9 j := by decide +kernel
theorem row10 : ∀ j : I, BlockOK 10 j := by decide +kernel
theorem row11 : ∀ j : I, BlockOK 11 j := by decide +kernel
theorem row12 : ∀ j : I, BlockOK 12 j := by decide +kernel
theorem row13 : ∀ j : I, BlockOK 13 j := by decide +kernel
theorem row14 : ∀ j : I, BlockOK 14 j := by decide +kernel
theorem row15 : ∀ j : I, BlockOK 15 j := by decide +kernel
theorem row16 : ∀ j : I, BlockOK 16 j := by decide +kernel
theorem row17 : ∀ j : I, BlockOK 17 j := by decide +kernel
theorem row18 : ∀ j : I, BlockOK 18 j := by decide +kernel
theorem row19 : ∀ j : I, BlockOK 19 j := by decide +kernel
theorem row20 : ∀ j : I, BlockOK 20 j := by decide +kernel
theorem row21 : ∀ j : I, BlockOK 21 j := by decide +kernel
theorem row22 : ∀ j : I, BlockOK 22 j := by decide +kernel
theorem row23 : ∀ j : I, BlockOK 23 j := by decide +kernel

theorem block_ok (i j : I) (a b : A) : block i j a b = target i j a b := by
  fin_cases i
  · exact row0 j a b
  · exact row1 j a b
  · exact row2 j a b
  · exact row3 j a b
  · exact row4 j a b
  · exact row5 j a b
  · exact row6 j a b
  · exact row7 j a b
  · exact row8 j a b
  · exact row9 j a b
  · exact row10 j a b
  · exact row11 j a b
  · exact row12 j a b
  · exact row13 j a b
  · exact row14 j a b
  · exact row15 j a b
  · exact row16 j a b
  · exact row17 j a b
  · exact row18 j a b
  · exact row19 j a b
  · exact row20 j a b
  · exact row21 j a b
  · exact row22 j a b
  · exact row23 j a b

#print axioms block_ok
#print axioms reverse_ok
#print axioms edge_ok
end D4.Pin.Finite
