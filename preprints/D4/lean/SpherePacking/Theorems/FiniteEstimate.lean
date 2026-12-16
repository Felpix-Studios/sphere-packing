import SpherePacking4

/-!
# The finite volume inequality with the full ambient count

Take a finite subset of the centres of any separated packing. On the
right only the enlarged balls about this subset appear. The left-hand
correction uses all neighbours in the ambient packing, even across the
boundary of the selected set.
Paper: the main theorem `thm:main`; see `verify:statement`.
-/
noncomputable section
namespace SpherePacking4
open MeasureTheory Metric Real
open scoped Classical

def ambientCount (X : Set Space) (p : Space) : ℝ :=
  ∑' q : Space, if q ∈ X ∧ q ≠ p then
    (max 0 (√8 - dist q p) / (√8 - 2))^3 else 0

lemma ambient_eq {X : Set Space} (h : Packing X) (p : Space) :
    ambientCount X p = D4.Window4.star h p := by
  unfold ambientCount D4.Window4.star D4.Physical.count
  rw [tsum_eq_sum (s := (D4.Window4.patch h p D4.R).erase p)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    rw [if_pos ⟨((D4.Window4.memPatch h).mp mem).1,ne⟩]
    rfl
  · intro q hq
    split
    · rename_i a
      have far : D4.R ≤ dist q p := by
        by_contra! lt
        exact hq (Finset.mem_erase.mpr ⟨a.2,(D4.Window4.memPatch h).mpr ⟨a.1,lt.le⟩⟩)
      exact D4.Physical.weight_zero far
    · rfl

theorem finite_volume {X : Set Space} (h : X.Pairwise fun x y => 2 ≤ dist x y)
    (s : Finset Space) (sub : (s : Set Space) ⊆ X) :
    0 ≤ (∑ p ∈ s, (24 - ambientCount X p)) ∧
    8 * (s.card : ℝ) + (∑ p ∈ s, (24 - ambientCount X p)) / 6 ≤
      volume.real (⋃ p ∈ (s : Set Space), closedBall p (√2)) := by
  have hs : D4.Window4.Packing (s : Set Space) := Set.Pairwise.mono sub h
  have signs := D4.Cell.cell_signs
  have cells := D4.Cell.finiteDeficit signs s hs
  have atZero : D4.Window4.IsPeriod X 0 := fun x => by simp
  have order (p : Space) : D4.Physical.count s p ≤ ambientCount X p := by
    rw [ambient_eq h]
    simpa only [add_zero] using D4.Window4.translatedUpper h s sub p atZero
  constructor
  · refine Finset.sum_nonneg fun p hp => sub_nonneg.mpr ?_
    rw [ambient_eq h]
    exact (D4.Global.local_count_checked (D4.Window4.patchPacking h p D4.R)
      (D4.Window4.patchCentre h (sub hp))).1
  · have cmp : (∑ p ∈ s, (24 - ambientCount X p)) ≤ D4.Window4.deficit s :=
      Finset.sum_le_sum fun p _ => sub_le_sub_left (order p) 24
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right cmp (by norm_num))) cells

end SpherePacking4
#print axioms SpherePacking4.finite_volume
