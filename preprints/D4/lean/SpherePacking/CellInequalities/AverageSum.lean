import AverageWeights
import FlagScalar
import FlagChain

/-! Average over the opposite triangles and their opposite edges.
Both endpoint flags of one edge have the same score.
Paper: averages over faces, `signs:averages`.
-/

noncomputable section
namespace D4.Cell.Flag
open scoped Classical

def nested {S : Finset E} (C : Flag.Chain S) (d : ℝ) : ℝ :=
  ∑ i ∈ S, bary S (C.c S) i *
    ∑ j ∈ S.erase i, bary (S.erase i) (C.c (S.erase i)) j *
      score (C.r ((S.erase i).erase j) ^ 2) (C.r (S.erase i) ^ 2) (C.r S ^ 2) d

#print axioms nested
end D4.Cell.Flag
