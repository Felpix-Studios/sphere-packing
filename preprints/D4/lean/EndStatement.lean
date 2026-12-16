import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The sphere packing problem in dimension 4

The four claims below concern unit balls. A packing is specified by its
centres. At each radius we may choose a new centre for the observation
ball. Only the last claim assumes that the packing is periodic.

This file states the claims using Mathlib alone. SpherePacking.lean
proves them.
-/

noncomputable section
namespace EndStatement
open MeasureTheory Metric Filter Real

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

/-- A finite set of representatives for the orbits of the translation group. -/
def Periodic (X : Set Space) : Prop :=
  ∃ s : Finset Space, ∀ x ∈ X, ∃ a ∈ s, ∀ z, z + (x - a) ∈ X ↔ z ∈ X

/-- The lattice √2 D₄, scaled so its shortest nonzero vectors have length two. -/
def lattice : Set Space :=
  {x | ∃ z : Fin 4 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = √2 * (z i : ℝ)}

def Copy (X : Set Space) : Prop :=
  ∃ p ∈ X, ∃ U : Space ≃ₗᵢ[ℝ] Space, X = (fun x => p + U x) '' lattice

/-- The greatest covered fraction among all packings. -/
def OptimalDensity : Prop :=
  IsGreatest (density '' {X : Set Space | Packing X}) (π ^ 2 / 16)

/-- The greatest upper number of centres per unit volume. -/
def OptimalCentreDensity : Prop :=
  IsGreatest (centreDensity '' {X : Set Space | Packing X}) (1 / 8)

/-- The same lattice realizes both maxima. -/
def Attainment : Prop :=
  Packing lattice ∧ Periodic lattice ∧
    density lattice = π ^ 2 / 16 ∧ centreDensity lattice = 1 / 8

/-- Within the periodic class either equality characterizes the lattice up to isometry. -/
def PeriodicUniqueness : Prop :=
  ∀ X : Set Space, Packing X → Periodic X →
    (density X = π ^ 2 / 16 ↔ Copy X) ∧ (centreDensity X = 1 / 8 ↔ Copy X)

end EndStatement
