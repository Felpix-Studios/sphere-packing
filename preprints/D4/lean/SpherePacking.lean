import PaperStatements
import KernelScope

/-!
# Proofs of the public statements

The claims are defined independently of the proof library. The first
four theorems project them from the sharp packing theorem. The remaining
theorems follow the numbering and notation of the paper.
-/

namespace SpherePacking
open EndStatement PaperStatements
open scoped Classical

theorem optimal_density : OptimalDensity :=
  SpherePacking4.sphere_packing.2.1

theorem optimal_centre_density : OptimalCentreDensity :=
  SpherePacking4.sphere_packing.2.2.1

theorem attainment : Attainment :=
  SpherePacking4.sphere_packing.2.2.2

theorem periodic_uniqueness : PeriodicUniqueness :=
  fun X h => (SpherePacking4.sphere_packing.1 X h).2.2.2

theorem theorem_1_1_a : Theorem_1_1_a :=
  fun _ h => SpherePacking4.finite_volume h

theorem theorem_1_1_b : Theorem_1_1_b := by
  intro X h
  obtain ⟨window, covered, centres, _⟩ := SpherePacking4.sphere_packing.1 X h
  exact ⟨window, covered, centres⟩

theorem theorem_1_1_c : Theorem_1_1_c :=
  ⟨attainment, periodic_uniqueness⟩

theorem theorem_1_1 : Theorem_1_1 :=
  ⟨theorem_1_1_a, theorem_1_1_b, theorem_1_1_c⟩

open D4.Window4 D4.Physical in
theorem proposition_2_1 : Proposition_2_1 := by
  intro X h p hp
  change D4.Window4.Packing X at h
  -- Intersecting with the closed ball of radius √8 keeps the entire
  -- positive support. Points exactly on the boundary have weight zero.
  let s := patch h p D4.R
  have hs : neighbours X p = (support s p : Set Space) := by
    ext q
    change (q ∈ X ∧ q ≠ p ∧ dist q p < D4.R) ↔ q ∈ support (patch h p D4.R) p
    rw [mem_support, memPatch h]
    exact ⟨fun ⟨hq, ne, lt⟩ => ⟨⟨ne, hq, lt.le⟩, lt⟩,
      fun ⟨⟨ne, hq, _⟩, lt⟩ => ⟨hq, ne, lt⟩⟩
  have hc : cubicCount X p = D4.Physical.count s p := SpherePacking4.ambient_eq h p
  obtain ⟨bound, eq⟩ := D4.Global.local_count_checked (patchPacking h p D4.R)
    (patchCentre h hp)
  rw [hc, hs]
  refine ⟨bound, eq.trans ?_⟩
  -- For a contact the direction multiplied by two is the displacement.
  unfold Regular24Cell regularDirections
  rw [Set.ncard_coe_finset]
  have restore (q) (hq : q ∈ support s p) (d : dist q p = 2) :
      (2 : ℝ) • direction p q = q - p := by
    rw [← d, direction_restore (mem_support.mp hq).1.1]
  refine and_congr_right fun _ => and_congr_right fun contact => ?_
  refine exists_congr fun U => forall_congr' fun v => imp_congr_right fun _ => ?_
  refine iff_congr (exists_congr fun q => and_congr_right fun hq => ?_) Iff.rfl
  rw [restore q hq (contact q hq)]

theorem one_hole : OneHole := SpherePacking4.one_hole

theorem open_balls : OpenBalls :=
  fun a ha => (SpherePacking4.all_balls.1 a ha).1

#print axioms optimal_density
#print axioms optimal_centre_density
#print axioms attainment
#print axioms periodic_uniqueness
#print axioms theorem_1_1_a
#print axioms theorem_1_1_b
#print axioms theorem_1_1_c
#print axioms theorem_1_1
#print axioms proposition_2_1
#print axioms one_hole
#print axioms open_balls
end SpherePacking
