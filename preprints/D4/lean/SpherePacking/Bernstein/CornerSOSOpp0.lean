import CornerChunkOpp00
import WordSquareJoin

namespace D4.Credit.Triple.Squares.CornerOpp0
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

theorem s0_nonneg : s0.Nonnegative :=
  join (ps:=[s0p0,s0p1,s0p2]) ⟨positive s0p0_checked, positive s0p1_checked, positive s0p2_checked, trivial⟩ s0_checked
#print axioms s0_nonneg

end D4.Credit.Triple.Squares.CornerOpp0
