import WordMixDoubleBoxII
import WordMixModelII
import WordSquaresDoubleII

namespace D4.Credit.Triple.MixII.Double
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
open Squares.DoubleII

def blocks : Pure.Dyadic := ⟨s0,s1,s2,s3,s4⟩
theorem positive : blocks.Good :=
  ⟨s0_nonneg,s1_nonneg,s2_nonneg,s3_nonneg,s4_nonneg⟩

theorem identity :
    Q.same 1024 (model.pair 1024 - Mixed.cost blocks 1024 75000 70741 100000) (gap.xyz 1024) = true := by
  decide +kernel

theorem passed {x y z r : ℝ} (h : (model.pair 1024).Valid 1024 x y z r)
    (tri : Block.triangle (3/4) 0.70741 x y z) : 0 ≤ r := by
  refine Mixed.base_le (d:=100000) (c:=75000) (b:=70741) (s:=blocks)
    h positive (by decide) (by decide) (by decide) identity bern_ok boxValid ?_
  rw [show ((75000:ℕ):ℝ)/((100000:ℕ):ℝ) = 3/4 by norm_num,
    show ((70741:ℕ):ℝ)/((100000:ℕ):ℝ) = 0.70741 by norm_num]
  exact tri

#print axioms identity
#print axioms passed

end D4.Credit.Triple.MixII.Double
