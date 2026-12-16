import TransverseStar
import CountReduced

/-!
# Exact-mass count specialized to a real four-dimensional packing

`actualCount` applies `Short.reduced` to the neighbors of a center.
The geometry of the packing gives feasibility, symmetry, positivity
and the projection bound. `Short.Reduced` supplies the three count
estimates and pairing. -/

noncomputable section
namespace D4
namespace Physical
open scoped Classical

def Certificates (L : Set E) : Prop :=
  ∀ s : Finset E, (s : Set E).Pairwise (fun x y => 2 ≤ dist x y) → ∀ o ∈ s,
    Short.Reduced (support s o) (cosine o) (regularDirections L s o)

theorem actualCount {s : Finset E} {o : E} {regular : Prop}
    (hs : (s : Set E).Pairwise (fun x y => 2 ≤ dist x y)) (ho : o ∈ s)
    (cert : Short.Reduced (support s o) (cosine o) regular) :
    count s o ≤ 24 ∧ (count s o = 24 ↔
      (support s o).card = 24 ∧ (∀ x ∈ support s o, dist x o = 2) ∧ regular) := by
  rw [count_eq_mass]
  simp_rw [← inward_one]
  exact Short.reduced (feasible hs ho) (fun i _ j _ => cosine_symm o i j)
    (support_diag s o) (support_lower s o) (support_positive s o) (support_projected s o) cert

#print axioms actualCount
end Physical
end D4
