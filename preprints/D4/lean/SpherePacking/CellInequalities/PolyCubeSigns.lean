import PolyCubeSound
import PolyCubeD0
import PolyCubeD1
import PolyCubeD2
import PolyCubeD3
import PolyCubeD4
import PolyCubeD5
import PolyLow

/-! All six coefficients d0, ..., d5 of the main polynomial and the two
prices L and U are nonnegative on the unit cube (`all_coeffs`). The
coefficients use the degree-16 Bernstein checker; the prices use their
degree-3 Bernstein forms in `PolyLow`.
Paper: the sign checks of `cells:checks`.
-/

namespace D4.Cell.Flag.Poly
open Form Cube

theorem all_coeffs {m t r : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ val m t r d0 ∧ 0 ≤ val m t r d1 ∧ 0 ≤ val m t r d2 ∧
    0 ≤ val m t r d3 ∧ 0 ≤ val m t r d4 ∧ 0 ≤ val m t r d5 ∧
    0 ≤ val m t r L ∧ 0 ≤ val m t r U :=
  ⟨Block.nonneg checkd0 hm hm' ht ht' hr hr',
   Block.nonneg checkd1 hm hm' ht ht' hr hr',
   Block.nonneg checkd2 hm hm' ht ht' hr hr',
   Block.nonneg checkd3 hm hm' ht ht' hr hr',
   Block.nonneg checkd4 hm hm' ht ht' hr hr',
   Block.nonneg checkd5 hm hm' ht ht' hr hr',
   nonnegL hm hm' ht ht' hr hr',
   nonnegU ht ht' hr hr'⟩

#print axioms all_coeffs
end D4.Cell.Flag.Poly
