import FiveSiteBound
import PyramidFlags

/-! The physical five-site sign from the scalar comparison, contact and
the two-site angle identity. Every deletion uses the original fan weights.
Paper: the proof for four and five sites, `signs:proof`.
-/
noncomputable section
namespace D4.Cell.Flag

theorem signs_five (cmp : Comparison) (ct : 0 ≤ contact) (angles : AnglePair) : signsOn 5 :=
  signs_from cmp ct (@pyramid_eq angles) (@face_volume)

#print axioms signs_five
end D4.Cell.Flag
