import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LiminfLimsup

/-!
Independent statement for the comparison of compiled types. No imports
from the proof. A different translation of the window may be chosen
at every radius in either upper density.
-/
namespace D4Reference
open MeasureTheory Metric Filter Real
open scoped Classical
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 4)

def separated (X : Set V) : Prop := X.Pairwise (fun x y => 2 ≤ dist x y)

def occupied (X : Set V) (p : V) (r : ℝ) :=
  volume.real (closedBall p r ∩ ⋃ x ∈ X, closedBall x 1) /
    volume.real (closedBall p r)

def upper (X : Set V) := limsup (fun r : ℝ => ⨆ p : V, occupied X p r) atTop

def centres (X : Set V) := limsup (fun r : ℝ => ⨆ p : V,
  ((X ∩ closedBall p r).ncard : ℝ) / volume.real (closedBall p r)) atTop

def periodic (X : Set V) : Prop :=
  ∃ reps : Finset V, ∀ x ∈ X, ∃ a ∈ reps, ∀ y, y + (x - a) ∈ X ↔ y ∈ X

def scaled : Set V :=
  {v | ∃ m : Fin 4 → ℤ, Even (∑ i, m i) ∧ ∀ i, v i = √2 * (m i : ℝ)}

def congruent (X : Set V) : Prop :=
  ∃ a ∈ X, ∃ T : V ≃ₗᵢ[ℝ] V, X = (fun v => a + T v) '' scaled

def full : Prop :=
  (∀ X : Set V, separated X →
    (∀ p : V, ∀ r : ℝ, 0 < r →
      occupied X p r ≤ π ^ 2 / 16 * (1 + (1 + √2) / r) ^ 4) ∧
    upper X ≤ π ^ 2 / 16 ∧ centres X ≤ 1 / 8 ∧
    (periodic X → (upper X = π ^ 2 / 16 ↔ congruent X) ∧
      (centres X = 1 / 8 ↔ congruent X))) ∧
  IsGreatest (upper '' {X : Set V | separated X}) (π ^ 2 / 16) ∧
  IsGreatest (centres '' {X : Set V | separated X}) (1 / 8) ∧
  separated scaled ∧ periodic scaled ∧ upper scaled = π ^ 2 / 16 ∧ centres scaled = 1 / 8

def bound (gap cap : ℝ) : Prop :=
  ∀ X : Set V, X.Pairwise (fun x y => gap ≤ dist x y) → upper X ≤ cap

def required : Prop := bound 2 (π ^ 2 / 16)
def wrongGap : Prop := bound 3 (π ^ 2 / 16)
def weakCap : Prop := bound 2 (π ^ 2 / 15)
def fixedWindow : Prop :=
  ∀ X : Set V, separated X → limsup (fun r => occupied X 0 r) atTop ≤ π ^ 2 / 16

/-! The four statements of `PaperStatements` that have a definitional reading.
Each is written here from the paper, then compared with the original. -/

/-- Weight of a neighbour at distance `r` in the cubic count: `((√8 - r)₊ / (√8 - 2))³`.
It equals one at contact and vanishes from `√8` on. -/
def weight (r : ℝ) : ℝ := (max 0 (√8 - r) / (√8 - 2)) ^ 3

/-- `B_X(p)`: the weights of all other centers of `X`, summed over the space. -/
def cubic (X : Set V) (p : V) : ℝ := ∑' q : V, if q ∈ X \ {p} then weight (dist q p) else 0

/-- Theorem 1.1(a). For a finite part `s` of a packing `X`, the balls of radius `√2`
about `s` have volume at least `8 #s` plus a sixth of the deficit `∑ (24 - B_X(p))`,
and the deficit is nonnegative. `B_X` sees all of `X`, not only `s`. -/
def finiteVolume : Prop :=
  ∀ X : Set V, separated X → ∀ s : Finset V, (↑s : Set V) ⊆ X →
    0 ≤ ∑ p ∈ s, (24 - cubic X p) ∧
    8 * (s.card : ℝ) + (∑ p ∈ s, (24 - cubic X p)) / 6 ≤
      volume.real (⋃ p ∈ s, closedBall p (√2))

/-- The lattice with the center at the origin removed. -/
def punctured : Set V := {v ∈ scaled | v ≠ 0}

/-- It keeps both densities, but it is neither periodic nor a copy of the lattice. -/
def oneHole : Prop :=
  separated punctured ∧ upper punctured = π ^ 2 / 16 ∧ centres punctured = 1 / 8 ∧
    ¬ periodic punctured ∧ ¬ congruent punctured

/-- Covered fraction for disjoint open balls of radius `a`, with windows at the origin. -/
def openUpper (a : ℝ) (X : Set V) : ℝ :=
  limsup (fun r : ℝ => volume.real (ball (0 : V) r ∩ ⋃ x ∈ X, ball x a) /
    volume.real (ball (0 : V) r)) atTop

/-- For every positive radius the greatest such density is `π² / 16`. -/
def openBalls : Prop :=
  ∀ a : ℝ, 0 < a →
    IsGreatest (openUpper a '' {X : Set V | X.Pairwise fun x y => Disjoint (ball x a) (ball y a)})
      (π ^ 2 / 16)

/-! One wrong variant of each, which must not match. -/

/-- Cutoff 3 instead of `√8`. -/
def cubicWide (X : Set V) (p : V) : ℝ :=
  ∑' q : V, if q ∈ X \ {p} then (max 0 (3 - dist q p) / (3 - 2)) ^ 3 else 0

/-- Nine instead of eight per center. -/
def finiteVolumeNine : Prop :=
  ∀ X : Set V, separated X → ∀ s : Finset V, (↑s : Set V) ⊆ X →
    0 ≤ ∑ p ∈ s, (24 - cubic X p) ∧
    9 * (s.card : ℝ) + (∑ p ∈ s, (24 - cubic X p)) / 6 ≤
      volume.real (⋃ p ∈ s, closedBall p (√2))

/-- Claims periodicity. -/
def oneHolePeriodic : Prop :=
  separated punctured ∧ upper punctured = π ^ 2 / 16 ∧ centres punctured = 1 / 8 ∧
    periodic punctured ∧ ¬ congruent punctured

/-- Allows radius zero. -/
def openBallsZero : Prop :=
  ∀ a : ℝ, 0 ≤ a →
    IsGreatest (openUpper a '' {X : Set V | X.Pairwise fun x y => Disjoint (ball x a) (ball y a)})
      (π ^ 2 / 16)

end
end D4Reference
