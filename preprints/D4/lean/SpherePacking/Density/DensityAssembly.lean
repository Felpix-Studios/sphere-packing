import DensityAttained
import CountInputs
import PhysicalCount
import SectorAccount

/-!
# The sharp packing statement in dimension four, from local inputs

The hypotheses are precisely the full-cell signs and the count evidence on
finite supports of high enough mass. The actual sector account, interval of
admissible physical radii, angle conventions, density limits, reference
packing and rigidity implication are internal to the formal argument.

No assumption on the centres outside a finite crop, saturation, or general
position appears in the density theorem.
Paper: the assembly of `thm:main` from `prop:cell`, `prop:local` and the pairing statement `pair:statement`.
-/

noncomputable section
namespace D4.Global
open D4.Window4
open D4.Rigidity (IsD4 scaledD4)
open Real Filter
open scoped Classical

/-- The three count certificates at every center of count at least 24. -/
def CountInputs : Prop :=
  ∀ s : Finset E, Packing (s : Set E) → ∀ o ∈ s, 24 ≤ Physical.count s o →
    Short.Inputs (Physical.support s o) (Physical.cosine o)

/-- Pairing at small radial excess for every admissible choice of
the inner 24 sites, including every ordering of ties. -/
def Pairing : Prop :=
  ∀ s : Finset E, Packing (s : Set E) → ∀ o ∈ s, 24 ≤ Physical.count s o →
    Short.SmallPairing (Physical.support s o) (Physical.cosine o)
      (Physical.regularDirections scaledD4 s o)

theorem sharpCount (inputs : CountInputs) (pair : Pairing) : LocalSharp := by
  intro s hs o ho
  rcases lt_or_ge (Physical.count s o) 24 with lo|hi
  · exact ⟨lo.le,fun e => (lo.ne e).elim⟩
  have cert := (inputs s hs o ho hi).reduce (pair s hs o ho hi)
    (Physical.support_diag s o) (Physical.support_lower s o) (Physical.support_positive s o)
  obtain ⟨h,eq⟩ := Physical.actualCount hs ho cert
  refine ⟨h,fun e => ?_⟩
  obtain ⟨_,dist2,reg⟩ := eq.mp e
  exact Physical.regular_lift (fun x hx => Physical.inward_one.mpr (dist2 x hx)) reg

/-- Upper densities over all packings, with window centres chosen independently
for every radius. -/
def densities : Set ℝ := upperDensity '' {X : Set E | Packing X}
def centreDensities : Set ℝ := upperCentres '' {X : Set E | Packing X}

theorem attained : π^2 / 16 ∈ densities ∧ 1 / 8 ∈ centreDensities := by
  have h := Rigidity.scaled_isD4
  exact ⟨⟨scaledD4,h.packing,h.density⟩,⟨scaledD4,h.packing,h.centre_density⟩⟩

theorem optimality (signs : Cell.FullSigns) (inputs : CountInputs) (pair : Pairing) :
    IsGreatest densities (π^2 / 16) ∧ IsGreatest centreDensities (1 / 8) := by
  have law := enlargementOfDeficit (Cell.finiteDeficit signs) (cubicOfSharp (sharpCount inputs pair))
  refine ⟨⟨attained.1,?_⟩,⟨attained.2,?_⟩⟩
  · rintro _ ⟨X,hX,rfl⟩
    exact upper law hX
  · rintro _ ⟨X,hX,rfl⟩
    exact upperCentreBound law hX

theorem classified (signs : Cell.FullSigns) (inputs : CountInputs) (pair : Pairing)
    {X : Set E} (h : Packing X) (per : Periodic X) :
    (upperDensity X = π^2 / 16 ↔ IsD4 X) ∧
    (upperCentres X = 1 / 8 ↔ IsD4 X) := by
  have rigid := periodicRigidity (Cell.finiteDeficit signs) (sharpCount inputs pair) h per
  exact ⟨⟨fun eq => rigid (Or.inl eq.ge),fun h => h.density⟩,
    ⟨fun eq => rigid (Or.inr eq.ge),fun h => h.centre_density⟩⟩

/-- One statement including the finite window, maxima, attainment and
classification. The three local hypotheses are intentionally explicit. -/
theorem assembly (signs : Cell.FullSigns) (inputs : CountInputs) (pair : Pairing) :
    (∀ X : Set E, Packing X →
      (∀ y : E, ∀ t : ℝ, 0 < t →
        fraction X y t ≤ π ^ 2 / 16 * (1 + (1 + √2) / t) ^ 4) ∧
      upperDensity X ≤ π ^ 2 / 16 ∧ upperCentres X ≤ 1 / 8 ∧
      (Periodic X → (upperDensity X = π ^ 2 / 16 ↔ IsD4 X) ∧
        (upperCentres X = 1 / 8 ↔ IsD4 X))) ∧
    IsGreatest densities (π^2 / 16) ∧ IsGreatest centreDensities (1 / 8) ∧
    Packing scaledD4 ∧ Periodic scaledD4 ∧
      upperDensity scaledD4 = π^2 / 16 ∧ upperCentres scaledD4 = 1 / 8 := by
  obtain ⟨best,bestC⟩ := optimality signs inputs pair
  have d := Rigidity.scaled_isD4
  refine ⟨?_,best,bestC,d.packing,d.periodic,d.density,d.centre_density⟩
  intro X h
  obtain ⟨all,ub,uc,_⟩ := localToGlobal (Cell.signedAccounts signs) (sharpCount inputs pair) X h
  exact ⟨all,ub,uc,classified signs inputs pair h⟩

#print axioms sharpCount
#print axioms attained
#print axioms optimality
#print axioms classified
#print axioms assembly
end D4.Global
