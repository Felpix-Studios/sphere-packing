import FlagPairCharge
import FlagPairWeight

/-! Exact paired flag score in both the four-site and five-site cases.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real Deformation SphereGram
open Cone

theorem anglePair : AnglePair := by
  intro B a b c d h ab hi
  have end₁ := h.swap.vertex_eq ab
  rw [vol,Gram.simplex_reindex] at end₁
  change angleAt (openSimplex B) (B (some 1)) =
    volume.real (openSimplex B) * (Flag.vertex a b c d / 2) at end₁
  rw [h.vertex_eq ab,end₁,h.edge_eq ab,h.weight_eq hi,vol,score]
  ring

#print axioms anglePair
end D4.Cell.Flag
