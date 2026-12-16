import CornerChunkRow00
import CornerChunkRow01
import CornerChunkRow02
import CornerChunkRow03
import CornerChunkRow04
import WordSquareJoin

namespace D4.Credit.Triple.Squares.CornerRow0
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

theorem s0_nonneg : s0.Nonnegative :=
  join (ps:=[s0p0,s0p1,s0p2]) ⟨positive s0p0_checked, positive s0p1_checked, positive s0p2_checked, trivial⟩ s0_checked
#print axioms s0_nonneg
theorem t0_nonneg : t0.Nonnegative := Squares.symm s0_nonneg t0_checked
#print axioms t0_nonneg
theorem s1_nonneg : s1.Nonnegative :=
  join (ps:=[s1p0,s1p1,s1p2]) ⟨positive s1p0_checked, positive s1p1_checked, positive s1p2_checked, trivial⟩ s1_checked
#print axioms s1_nonneg
theorem t1_nonneg : t1.Nonnegative := Squares.symm s1_nonneg t1_checked
#print axioms t1_nonneg
theorem s2_nonneg : s2.Nonnegative :=
  join (ps:=[s2p0,s2p1]) ⟨positive s2p0_checked, positive s2p1_checked, trivial⟩ s2_checked
#print axioms s2_nonneg
theorem t2_nonneg : t2.Nonnegative := Squares.symm s2_nonneg t2_checked
#print axioms t2_nonneg
theorem s3_nonneg : s3.Nonnegative :=
  positive s3_checked
#print axioms s3_nonneg
theorem t3_nonneg : t3.Nonnegative := Squares.symm s3_nonneg t3_checked
#print axioms t3_nonneg
theorem s4_nonneg : s4.Nonnegative :=
  join (ps:=[s4p0,s4p1]) ⟨positive s4p0_checked, positive s4p1_checked, trivial⟩ s4_checked
#print axioms s4_nonneg
theorem t4_nonneg : t4.Nonnegative := Squares.symm s4_nonneg t4_checked
#print axioms t4_nonneg

end D4.Credit.Triple.Squares.CornerRow0
