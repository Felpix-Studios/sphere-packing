import FinitePatch

/-!
# Displacements and periodic loss

Suppose one centre p has star count m < 24. Each centre in a window comes
from a representative a by translating the entire packing. Translating p
by the same period gives a deficient centre in a slightly larger window.
At most as many centres use any one image as there are representatives.

A finite sector inequality with local deficits now gives a strict density
bound, with no quotient of cells and no assumption that a contact edge
has endpoints in different translation classes.
Paper: deficits recur in a periodic packing, `window:deficits`.
-/

noncomputable section
namespace D4
namespace Window4
open MeasureTheory Metric Filter Real Finset
open scoped Classical

def shiftRadius (u : Finset E) (p : E) : ℝ := ∑ a ∈ u, dist p a

def deficient (s : Finset E) (m : ℝ) : Finset E :=
  s.filter fun z => Physical.count s z ≤ m

theorem shiftNonneg (u : Finset E) (p : E) : 0 ≤ shiftRadius u p :=
  sum_nonneg fun _ _ => dist_nonneg

theorem deficitTotal (bound : CubicBound) (s : Finset E) (hs : Packing (s : Set E))
    (m : ℝ) : (24 - m) * (deficient s m).card ≤ deficit s := by
  calc
    _ = ∑ _z ∈ deficient s m, (24 - m) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ deficient s m, (24 - Physical.count s z) :=
      sum_le_sum fun _ hz => sub_le_sub_left (mem_filter.mp hz).2 24
    _ ≤ deficit s := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun z hz _ => sub_nonneg.mpr (bound s hs z hz)

variable {X : Set E} (h : Packing X)

theorem displaced {u : Finset E}
    (repr : ∀ x ∈ X, ∃ a ∈ u, IsPeriod X (x - a))
    {p : E} (hp : p ∈ X) (y : E) (r : ℝ) :
    count X y r ≤ (u.card : ℝ) *
      (deficient (patch h y (r + shiftRadius u p)) (star h p)).card := by
  let s := patch h y (r + shiftRadius u p)
  let bad := deficient s (star h p)
  let pre : E × E → E := fun az => az.2 - p + az.1
  have sub : patch h y r ⊆ (u ×ˢ bad).image pre := by
    intro x hx
    obtain ⟨xX, xr⟩ := (memPatch h).mp hx
    obtain ⟨a, ha, v⟩ := repr x xX
    have d : dist p a ≤ shiftRadius u p := single_le_sum
      (f := fun a => dist p a) (fun _ _ => dist_nonneg) ha
    have dz : dist (p + (x - a)) x = dist p a := by
      rw [dist_eq_norm, dist_eq_norm, show p + (x - a) - x = p - a by abel]
    have mem : p + (x - a) ∈ s := by
      refine (memPatch h).mpr ⟨(v p).mpr hp, ?_⟩
      linarith only [dist_triangle (p + (x - a)) x y, dz, d, xr]
    have subX : (s : Set E) ⊆ X := fun _ hw => ((memPatch h).mp hw).1
    have low := translatedUpper h s subX p v
    refine mem_image.mpr ⟨(a, p + (x - a)), mem_product.mpr ⟨ha, mem_filter.mpr ⟨mem, low⟩⟩, ?_⟩
    dsimp only [pre]
    abel
  have nat : (patch h y r).card ≤ u.card * bad.card := by
    simpa only [card_product] using (card_le_card sub).trans card_image_le
  rw [← patchCard h y r]
  exact_mod_cast nat

include h in
theorem patchCountMono (y : E) (r : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    count X y r ≤ count X y (r+d) := by
  rw [← patchCard h y r, ← patchCard h y (r+d)]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hX,hr⟩ := (memPatch h).mp hz
  exact (memPatch h).mpr ⟨hX, hr.trans (le_add_of_nonneg_right hd)⟩

theorem volumeDeficit (cells : FiniteDeficit) (y : E) {r : ℝ} (hr : 0 ≤ r) :
    8 * count X y r + deficit (patch h y r) / 6 ≤ π ^ 2 / 2 * (r + √2) ^ 4 := by
  have c := cells _ (patchPacking h y r)
  rw [patchSet h y r, patchCard h y r] at c
  rw [← ballVolume y (by positivity : 0 ≤ r + √2)]
  exact c.trans (measureReal_mono (regionSubset X y r (√2)) measure_closedBall_lt_top.ne)

/-- One fixed loss in every orbit gives a fixed gain in the volume per centre. -/
theorem uniformGain (cells : FiniteDeficit) (bound : CubicBound)
    (per : Periodic X) {p : E} (hp : p ∈ X) (low : star h p < 24) :
    ∃ k d : ℝ, 1 < k ∧ ∀ y : E, ∀ r : ℝ, 0 ≤ r →
      8 * (k * count X y r) ≤ π ^ 2 / 2 * (r + d) ^ 4 := by
  obtain ⟨u, repr⟩ := per
  obtain ⟨a, ha, _⟩ := repr p hp
  have cardpos : 0 < (u.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha⟩)
  let k := 1 + (24 - star h p) / (48 * (u.card : ℝ))
  have gap : 0 < 24 - star h p := sub_pos.mpr low
  refine ⟨k, shiftRadius u p + √2, lt_add_of_pos_right 1 (by positivity), ?_⟩
  intro y r hr
  let s := patch h y (r + shiftRadius u p)
  have paid : (24 - star h p) * count X y r / u.card ≤ deficit s := by
    apply (div_le_iff₀ cardpos).mpr
    have a1 := mul_le_mul_of_nonneg_left (displaced h repr hp y r) gap.le
    have a2 := mul_le_mul_of_nonneg_right (deficitTotal bound s (patchPacking h _ _) (star h p))
      cardpos.le
    change (24 - star h p) * count X y r ≤
      (24 - star h p) * (u.card * ((deficient s (star h p)).card : ℝ)) at a1
    linarith only [a1,a2]
  have vs := volumeDeficit h cells y (add_nonneg hr (shiftNonneg u p))
  rw [add_assoc] at vs
  calc
    _ = 8 * count X y r + ((24 - star h p) * count X y r / u.card) / 6 := by
      dsimp only [k]
      field_simp
      ring
    _ ≤ 8 * count X y (r + shiftRadius u p) + deficit s / 6 := by
      linarith only [paid, patchCountMono h y r (shiftNonneg u p)]
    _ ≤ _ := vs

theorem strictDensity (cells : FiniteDeficit) (bound : CubicBound)
    (per : Periodic X) {p : E} (hp : p ∈ X) (low : star h p < 24) :
    upperDensity X < π ^ 2 / 16 ∧ upperCentres X < 1 / 8 := by
  obtain ⟨k, d, hk, gain⟩ := uniformGain h cells bound per hp low
  have kp : 0 < k := by linarith
  constructor
  · have strict : (π ^ 2 / 2 / k) / 8 < π ^ 2 / 16 := by
      rw [← @Window.sharp (π ^ 2 / 2) π rfl]
      exact div_lt_div_of_pos_right (div_lt_self (by positivity) hk) (by norm_num)
    apply lt_of_le_of_lt _ strict
    apply limsupSup (d := 1+d) (fractionNonneg X)
    intro y t ht
    have g := gain y (t+1) (by positivity)
    rw [add_assoc] at g
    rw [fraction, ballVolume y ht.le]
    apply ratio ht (by positivity) _ g
    simpa only [← mul_assoc, div_mul_cancel₀ _ kp.ne'] using coveredBound h y t
  · have strict : (1 / k) / 8 < 1 / 8 :=
      div_lt_div_of_pos_right (div_lt_self one_pos hk) (by norm_num)
    apply lt_of_le_of_lt _ strict
    apply limsupSup (d := d) (centreNonneg X)
    intro y t ht
    rw [centreRatio, ballVolume y ht.le]
    apply ratio ht (by positivity) _ (gain y t ht.le)
    rw [← mul_assoc, div_mul_cancel₀ _ kp.ne', one_mul]

theorem periodicSharp (cells : FiniteDeficit) (bound : CubicBound)
    (per : Periodic X) (sharp : π ^ 2 / 16 ≤ upperDensity X ∨ 1 / 8 ≤ upperCentres X) :
    ∀ p ∈ X, star h p = 24 := by
  intro p hp
  refine (starBound h bound hp).eq_or_lt.resolve_right ?_
  intro low
  obtain ⟨v,c⟩ := strictDensity h cells bound per hp low
  exact sharp.elim (not_le.mpr v) (not_le.mpr c)

#print axioms shiftNonneg
#print axioms deficitTotal
#print axioms displaced
#print axioms patchCountMono
#print axioms volumeDeficit
#print axioms uniformGain
#print axioms strictDensity
#print axioms periodicSharp
end Window4
end D4
