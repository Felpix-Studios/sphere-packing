import LineGeometry

/-!
# Signed line costs

Ordered sums and a zero diagonal are used throughout. The negative
part of the midpoint products is at most six times the midpoint energy.
Paper: rounding twelve lines to three cliques, `pair:lines`.
-/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}
def double (L : Finset ι) (f : ι → ι → ℝ) := ∑ i ∈ L, ∑ j ∈ L, f i j

lemma double_mono {f g : ι → ι → ℝ} (h : ∀ i ∈ L, ∀ j ∈ L, f i j ≤ g i j) :
    double L f ≤ double L g := sum_le_sum fun i hi => sum_le_sum (h i hi)

lemma double_eq {f g : ι → ι → ℝ} (h : ∀ i ∈ L, ∀ j ∈ L, f i j = g i j) :
    double L f = double L g := sum_congr rfl fun i hi => sum_congr rfl (h i hi)

lemma double_nonneg {f : ι → ι → ℝ} (h : ∀ i ∈ L, ∀ j ∈ L, 0 ≤ f i j) :
    0 ≤ double L f := sum_nonneg fun i hi => sum_nonneg (h i hi)

lemma Lines.mid_dot (h : Lines L v m a d) :
    double L (fun i j => max 0 (-⟪m i,m j⟫)) ≤ 6 * (∑ i ∈ L, ‖m i‖^2) := by
  have h1 : 0 ≤ double L (fun i j => ⟪m i,m j⟫) := by
    rw [double]
    simp_rw [← inner_sum,← sum_inner,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have h2 : double L (fun i j => ‖m i‖ * ‖m j‖) ≤ 12 * (∑ i ∈ L, ‖m i‖^2) := by
    have hx := sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℝ)) (fun i => ‖m i‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,h.card,mul_one] at hx
    simp only [double,← mul_sum,← sum_mul,← sq]
    norm_num at hx
    exact hx
  have h3 := double_mono (L := L)
    (f := fun i j => 2*max 0 (-⟪m i,m j⟫) + ⟪m i,m j⟫)
    (g := fun i j => ‖m i‖ * ‖m j‖) (by
      intro i _ j _
      have hu := abs_real_inner_le_norm (m i) (m j)
      rcases le_total 0 (-⟪m i,m j⟫) with hl|hl
      · rw [max_eq_right hl]
        linarith [neg_le_abs ⟪m i,m j⟫]
      rw [max_eq_left hl]
      linarith [le_abs_self ⟪m i,m j⟫])
  simp only [double,sum_add_distrib,← mul_sum] at h3 h2 h1
  unfold double
  linarith

variable [DecidableEq ι]

lemma Lines.twomids (h : Lines L v m a d) {i j : ι} (hi : i ∈ L) (hj : j ∈ L)
    (hne : i ≠ j) : ‖m i‖^2 + ‖m j‖^2 < 0.005 ∧ d i + d j < 0.0001 := by
  have pair (g : ι → ℝ) (hg : ∀ i ∈ L, 0 ≤ g i) : g i + g j ≤ ∑ k ∈ L, g k := by
    rw [← add_sum_erase _ _ hi]
    exact add_le_add_right (single_le_sum (fun k h => hg k (mem_of_mem_erase h))
      (mem_erase.mpr ⟨hne.symm,hj⟩)) _
  exact ⟨(pair (fun k => ‖m k‖^2) (fun _ _ => sq_nonneg _)).trans_lt h.mid,
    (pair d h.radial).trans_lt h.budget⟩

lemma Lines.scale (h : Lines L v m a d) (i : ι) (hi : i ∈ L) :
    0.997 < a i ∧ a i ≤ 1 ∧ 1-a i ≤ 0.501*‖m i‖^2 := by
  have hm : ‖m i‖^2 < 0.005 :=
    (single_le_sum (fun j _ => sq_nonneg ‖m j‖) hi).trans_lt h.mid
  have hl : 0.997 < a i := by nlinarith [h.balance i hi,h.pos i hi]
  have hu : a i ≤ 1 := by nlinarith [h.balance i hi,sq_nonneg ‖m i‖]
  refine ⟨hl,hu,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl.le),h.balance i hi]

def debt (m : ι → E) (d : ι → ℝ) (i j : ι) :=
  if i=j then (0:ℝ) else
    0.2505*(‖m i‖^2+‖m j‖^2) + max 0 (-⟪m i,m j⟫) + (d i+d j)/8

lemma Lines.line_cap (h : Lines L v m a d) {i j : ι} (hi : i ∈ L) (hj : j ∈ L)
    (hne : i ≠ j) : 0.997 * max 0 (|⟪v i,v j⟫| - 1/2) ≤ debt m d i j ∧
    |⟪v i,v j⟫| < 0.504 := by
  obtain ⟨hm,hd⟩ := h.twomids hi hj hne
  obtain ⟨hi1,hi2,hi3⟩ := h.scale i hi
  obtain ⟨hj1,hj2,hj3⟩ := h.scale j hj
  have ht : 1 - a i * a j ≤ 0.501 * (‖m i‖^2 + ‖m j‖^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi2) (sub_nonneg.mpr hj2)]
  have hk : 0.997 < a i * a j := by linarith
  have hp : 0.997 * max 0 (|⟪v i,v j⟫| - 1/2) ≤ debt m d i j := by
    rw [debt,if_neg hne]
    rcases le_total 0 (|⟪v i,v j⟫| - 1/2) with he|he
    · rw [max_eq_right he]
      linarith only [mul_le_mul_of_nonneg_right hk.le he,ht,h.cap _ hi _ hj hne,
        le_max_right 0 (-⟪m i,m j⟫)]
    rw [max_eq_left he,mul_zero]
    have := h.radial i hi
    have := h.radial j hj
    positivity
  have hs : max 0 (-⟪m i,m j⟫) < 0.0025 := by
    apply max_lt (by norm_num)
    nlinarith [abs_real_inner_le_norm (m i) (m j),neg_le_abs ⟪m i,m j⟫,
      sq_nonneg (‖m i‖-‖m j‖)]
  refine ⟨hp,?_⟩
  rw [debt,if_neg hne] at hp
  linarith only [hp,hs,hm,hd,le_max_right 0 (|⟪v i,v j⟫| - 1/2)]

#print axioms Lines.line_cap

end D4.Pin
