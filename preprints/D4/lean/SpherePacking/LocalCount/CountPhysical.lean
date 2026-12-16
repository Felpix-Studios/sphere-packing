import CountLocal
import CountAll

/-!
# The local count (Proposition 2.1)

`count_checked` supplies the count input to `DensityAssembly`, where
`sharpCount` also uses pairing. For Proposition 2.1, `local_count_checked`
applies both steps directly to a finite packing. The public theorem
restricts the packing to the ball of radius √8 about the chosen center.

* `Tuple.payload` in `CountAll` collects the three quartet inequalities.
* `Quartets.checks` adds the lower order inequalities. In `CountPointwise`,
  `Checks.four` specializes them to a realized star and `Four.inputs`
  gives `Short.Inputs`.
* In `CountReduced`, `Inputs.reduce` uses pairing (`Pin.Charge.physical`
  in `CreditComplete`) to form `Short.Reduced`. Then `Reduced.cert` adds
  the exterior and single-site estimates.
* In `PreferredCount`, `normalized` classifies the stars of mass 24 and
  `cubic` deduces the bound for every mass.
-/
noncomputable section
namespace D4.Global
open Physical
open Rigidity (scaledD4)
open scoped Classical

theorem count_checked : CountInputs :=
  fun s _ o _ _ => Tuple.countInputs (support_realized s o)

theorem local_count_checked {s : Finset E} {o : E}
    (hs : Window4.Packing (s : Set E)) (ho : o ∈ s) :
    count s o ≤ 24 ∧ (count s o = 24 ↔
      (support s o).card = 24 ∧ (∀ x ∈ support s o, dist x o = 2) ∧
        regularDirections scaledD4 s o) :=
  Tuple.payload.actual hs ho

#print axioms count_checked
#print axioms local_count_checked
end D4.Global
