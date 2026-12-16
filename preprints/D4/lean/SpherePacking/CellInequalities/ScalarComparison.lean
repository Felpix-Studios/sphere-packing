import ScalarAssembly
import ContactComparison
import StretchComparison

/-! The comparison for all admissible squared radii, including d = 2.
All sign and integration premises are discharged.
Paper: the comparison inequality, `signs:comparison`, proved in `cells:comparison`.
-/
namespace D4.Cell.Flag

theorem comparison : Comparison := comparison_of edge_comparison contact_comparison

#print axioms comparison
end D4.Cell.Flag
