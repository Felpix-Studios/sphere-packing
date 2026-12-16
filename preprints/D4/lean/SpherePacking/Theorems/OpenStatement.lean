import AllBalls

/-!
# The open-ball theorem in Mathlib notation

These applications test the public statement directly on pairwise disjoint
balls in Euclidean space. The first two estimates allow moving windows.
The maximum and the equality test use windows centred at zero.
Paper: the main theorem `thm:main`; see `verify:statement`.
-/

open MeasureTheory Metric Filter Real
open scoped Classical Pointwise

example (a : ℝ) (ha : 0 < a) (X : Set (EuclideanSpace ℝ (Fin 4)))
    (h : X.PairwiseDisjoint fun x => ball x a)
    (y : EuclideanSpace ℝ (Fin 4)) (t : ℝ) (ht : 0 < t) :
    volume.real (ball y t ∩ ⋃ x ∈ X, ball x a) / volume.real (ball y t)
      ≤ π ^ 2 / 16 * (1 + a * (1 + √2) / t) ^ 4 :=
  ((SpherePacking4.all_balls.1 a ha).2.2 X h).1 y t ht

example (a : ℝ) (ha : 0 < a) (X : Set (EuclideanSpace ℝ (Fin 4)))
    (h : X.PairwiseDisjoint fun x => ball x a)
    {ι : Type*} {f : Filter ι} [NeBot f] {r : ι → ℝ} (hr : Tendsto r f atTop)
    (y : ι → EuclideanSpace ℝ (Fin 4)) :
    limsup (fun i =>
      volume.real (ball (y i) (r i) ∩ ⋃ x ∈ X, ball x a) /
      volume.real (ball (y i) (r i))) f ≤ π ^ 2 / 16 :=
  SpherePacking4.disjoint_ball_density a ha X h hr y

/- The supremum over all packings is attained at every common radius. -/
example (a : ℝ) (ha : 0 < a) :
    IsGreatest
      ((fun X : Set (EuclideanSpace ℝ (Fin 4)) =>
         limsup (fun t : ℝ =>
           volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) t ∩ ⋃ x ∈ X, ball x a) /
           volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) t)) atTop) ''
       {X : Set (EuclideanSpace ℝ (Fin 4)) | X.PairwiseDisjoint fun x => ball x a})
      (π ^ 2 / 16) :=
  (SpherePacking4.all_balls.1 a ha).1

/- A real basis of periods is enough for uniqueness. After division by the
radius, the centres form a translate and rotation or reflection of √2 D₄. -/
example (a : ℝ) (ha : 0 < a) (X : Set (EuclideanSpace ℝ (Fin 4)))
    (h : X.PairwiseDisjoint fun x => ball x a)
    (b : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (periods : ∀ i z, z + b i ∈ X ↔ z ∈ X) :
    (limsup (fun t : ℝ =>
       volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) t ∩ ⋃ x ∈ X, ball x a) /
       volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) t)) atTop = π ^ 2 / 16 ↔
     ∃ p ∈ a⁻¹ • X,
     ∃ U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
       a⁻¹ • X = (fun x => p + U x) ''
         {x : EuclideanSpace ℝ (Fin 4) | ∃ z : Fin 4 → ℤ,
           Even (∑ i, z i) ∧ ∀ i, x i = √2 * (z i : ℝ)}) :=
  ((SpherePacking4.all_balls.1 a ha).2.2 X h).2.2 ⟨b, periods⟩

#print axioms SpherePacking4.disjoint_ball_density
