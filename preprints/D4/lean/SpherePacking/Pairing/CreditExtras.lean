import FourCreditFlat1
import CreditTables
import CreditFlat2
import CreditFlat9
import CreditFlat10
import CreditFlat11
import CreditPartition

/-! Constant, determinant and three elementary minor rows.
These five weights remain nonnegative throughout the enlarged cap. -/
namespace D4.Pin.Charge.Quartet
open Six Six.Frac

theorem extra_pos {s : Points} (v : valid s) : 0 ≤ observe s extra := by
  have h : Tuple.Shape (↑(20001:ℕ)/↑(40000:ℕ):ℝ) s.x s.y s.z s.u s.v s.w := by
    norm_num only [Nat.cast_ofNat]
    exact v
  have hd : 0 < (40000:ℕ) := by decide
  simp only [observe,extra,add_eq]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (S4.part_pos G1.pos hd h) (S4.part_pos G2.pos hd h))
    (S4.part_pos G9.pos hd h)) (S4.part_pos G10.pos hd h)) (S4.part_pos G11.pos hd h)

#print axioms extra_pos
end D4.Pin.Charge.Quartet
