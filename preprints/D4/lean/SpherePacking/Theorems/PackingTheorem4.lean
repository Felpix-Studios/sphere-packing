import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Unit sphere packing in dimension four

This statement uses only Mathlib. The upper densities allow the centre
of the observation ball to vary independently at each radius.
Paper: the main theorem `thm:main`; see `verify:statement`.
-/
noncomputable section
namespace SpherePacking4
open MeasureTheory Metric Filter Real
open scoped Classical

abbrev Space := EuclideanSpace ℝ (Fin 4)

def Packing (X : Set Space) : Prop :=
  X.Pairwise fun x y => 2 ≤ dist x y

def fraction (X : Set Space) (y : Space) (t : ℝ) : ℝ :=
  volume.real (closedBall y t ∩ ⋃ x ∈ X, closedBall x 1) /
    volume.real (closedBall y t)

def density (X : Set Space) : ℝ :=
  limsup (fun t : ℝ => ⨆ y : Space, fraction X y t) atTop

def centreDensity (X : Set Space) : ℝ :=
  limsup (fun t : ℝ => ⨆ y : Space,
    ((X ∩ closedBall y t).ncard : ℝ) / volume.real (closedBall y t)) atTop

/-- Finitely many equivalence classes under the translation symmetries of X. -/
def Periodic (X : Set Space) : Prop :=
  ∃ s : Finset Space, ∀ x ∈ X, ∃ a ∈ s, ∀ z, z + (x - a) ∈ X ↔ z ∈ X

/-- Integer coordinate vectors of even sum, scaled to minimum distance 2. -/
def lattice : Set Space :=
  {x | ∃ z : Fin 4 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = √2 * (z i : ℝ)}

def Copy (X : Set Space) : Prop :=
  ∃ p ∈ X, ∃ U : Space ≃ₗᵢ[ℝ] Space, X = (fun x => p + U x) '' lattice

def Statement : Prop :=
  (∀ X : Set Space, Packing X →
    (∀ y : Space, ∀ t : ℝ, 0 < t →
      fraction X y t ≤ π ^ 2 / 16 * (1 + (1 + √2) / t) ^ 4) ∧
    density X ≤ π ^ 2 / 16 ∧ centreDensity X ≤ 1 / 8 ∧
    (Periodic X → (density X = π ^ 2 / 16 ↔ Copy X) ∧
      (centreDensity X = 1 / 8 ↔ Copy X))) ∧
  IsGreatest (density '' {X : Set Space | Packing X}) (π ^ 2 / 16) ∧
  IsGreatest (centreDensity '' {X : Set Space | Packing X}) (1 / 8) ∧
  Packing lattice ∧ Periodic lattice ∧
    density lattice = π ^ 2 / 16 ∧ centreDensity lattice = 1 / 8

end SpherePacking4

#print axioms SpherePacking4.Statement
