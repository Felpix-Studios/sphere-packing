import WordMixRightBoxII
import WordMixModelII
import WordSquaresRightII

namespace D4.Credit.Triple.MixII.Right
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
open Squares.RightII

def blocks : Pure.Dyadic := ⟨s0,s1,s2,s3,s4⟩
theorem positive : blocks.Good :=
  ⟨s0_nonneg,s1_nonneg,s2_nonneg,s3_nonneg,s4_nonneg⟩

theorem identity :
    Q.same 1344 (model.right 1344 - Mixed.cost blocks 1344 257423 353705 500000) (gap.xyz 1344) = true := by
  decide +kernel

theorem passed {x y z r : ℝ} (h : (model.right 1344).Valid 1344 x y z r)
    (tri : Block.triangle (0.514846) 0.70741 x y z) : 0 ≤ r := by
  refine Mixed.base_le (d:=500000) (c:=257423) (b:=353705) (s:=blocks)
    h positive (by decide) (by decide) (by decide) identity bern_ok boxValid ?_
  rw [show ((257423:ℕ):ℝ)/((500000:ℕ):ℝ) = 0.514846 by norm_num,
    show ((353705:ℕ):ℝ)/((500000:ℕ):ℝ) = 0.70741 by norm_num]
  exact tri

#print axioms identity
#print axioms passed

end D4.Credit.Triple.MixII.Right
