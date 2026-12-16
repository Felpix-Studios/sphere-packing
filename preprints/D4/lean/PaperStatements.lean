import EndStatement

/-!
# Statements from the paper

Theorem 1.1, Proposition 2.1 and two consequences in the introduction.
The definitions of packing, density and the lattice are in EndStatement.
This file imports no proofs from the project.
-/

noncomputable section
namespace PaperStatements
open EndStatement MeasureTheory Metric Filter
open scoped Classical Real

/-- The cubic count B_X(p). Only neighbours at distance less than √8 contribute. -/
def cubicCount (X : Set Space) (p : Space) : ℝ :=
  ∑' q : Space, if q ∈ X ∧ q ≠ p then
    (max 0 (√8 - dist q p) / (√8 - 2)) ^ 3 else 0

/-- Theorem 1.1(a), equation (1). The sum uses the entire ambient packing X
even when the finite set s omits some neighbours of a centre. -/
def Theorem_1_1_a : Prop :=
  ∀ X : Set Space, Packing X → ∀ s : Finset Space, (s : Set Space) ⊆ X →
    0 ≤ (∑ p ∈ s, (24 - cubicCount X p)) ∧
    8 * (s.card : ℝ) + (∑ p ∈ s, (24 - cubicCount X p)) / 6 ≤
      volume.real (⋃ p ∈ (s : Set Space), closedBall p (√2))

/-- Theorem 1.1(b), equation (2) and the two upper densities. -/
def Theorem_1_1_b : Prop :=
  ∀ X : Set Space, Packing X →
    (∀ y : Space, ∀ t : ℝ, 0 < t →
      fraction X y t ≤ π ^ 2 / 16 * (1 + (1 + √2) / t) ^ 4) ∧
    density X ≤ π ^ 2 / 16 ∧ centreDensity X ≤ 1 / 8

/-- Theorem 1.1(c). -/
def Theorem_1_1_c : Prop := Attainment ∧ PeriodicUniqueness

def Theorem_1_1 : Prop := Theorem_1_1_a ∧ Theorem_1_1_b ∧ Theorem_1_1_c

def neighbours (X : Set Space) (p : Space) : Set Space :=
  {q | q ∈ X ∧ q ≠ p ∧ dist q p < √8}

/-- A regular 24-cell of radius two about p. In a suitable orthonormal
frame its displacement vectors form the length-two shell of √2 D₄. -/
def Regular24Cell (S : Set Space) (p : Space) : Prop :=
  S.ncard = 24 ∧ (∀ q ∈ S, dist q p = 2) ∧
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ v, ‖v‖ = 2 →
      ((∃ q ∈ S, q - p = U v) ↔ v ∈ lattice)

/-- Proposition 2.1, equation (3). -/
def Proposition_2_1 : Prop :=
  ∀ X : Set Space, Packing X → ∀ p ∈ X,
    cubicCount X p ≤ 24 ∧
      (cubicCount X p = 24 ↔ Regular24Cell (neighbours X p) p)

/-- Removing the origin preserves both densities and destroys periodicity. -/
def OneHole : Prop :=
  Packing (lattice \ {0}) ∧ density (lattice \ {0}) = π ^ 2 / 16 ∧
    centreDensity (lattice \ {0}) = 1 / 8 ∧
    ¬ Periodic (lattice \ {0}) ∧ ¬ Copy (lattice \ {0})

/-- Open balls of any common positive radius, with windows centred at zero. -/
def OpenBalls : Prop :=
  ∀ a : ℝ, 0 < a →
    IsGreatest
      ((fun X : Set Space => limsup (fun t : ℝ =>
        volume.real (ball (0 : Space) t ∩ ⋃ x ∈ X, ball x a) /
          volume.real (ball (0 : Space) t)) atTop) ''
        {X : Set Space | X.PairwiseDisjoint fun x => ball x a})
      (π ^ 2 / 16)

end PaperStatements
