import LineCost

/-! # The aggregate negative and squared negative costs.
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}

lemma off_sum (hc : L.card = 12) (w : ι → ℝ) :
    double L (fun i j => if i=j then 0 else w i + w j) = 22 * ∑ i ∈ L, w i := by
  have he : ∀ i j : ι, (if i=j then 0 else w i + w j) =
      w i + w j - (if i=j then 2*w j else 0) := by
    intro i j
    by_cases e : i=j
    · subst j; simp; ring
    simp [e]
  simp_rw [double,he,sum_sub_distrib,sum_add_distrib,sum_ite_eq]
  rw [sum_congr (s₁ := L) (s₂ := L) (f := fun i => if i ∈ L then 2 * w i else 0)
    (g := fun i => 2 * w i) rfl (fun _ hi => if_pos hi)]
  simp only [sum_const,hc,nsmul_eq_mul,← mul_sum]
  norm_num
  ring

lemma Lines.budget_total (h : Lines L v m a d) :
    double L (debt m d) < 0.058 := by
  have hh := double_mono (L := L) (f := debt m d)
    (g := fun i j => (if i=j then 0 else (0.2505 * ‖m i‖ ^ 2 + d i/8) +
      (0.2505 * ‖m j‖ ^ 2 + d j/8)) + max 0 (-⟪m i,m j⟫)) (by
      intro i _ j _
      by_cases he : i=j
      · subst j
        simp [debt]
      rw [debt,if_neg he,if_neg he]
      linarith)
  have h1 := off_sum h.card (fun i => 0.2505 * ‖m i‖ ^ 2 + d i/8)
  have h2 := h.mid_dot
  simp only [double,sum_add_distrib, ← mul_sum, ← sum_div] at hh h1 h2 ⊢
  linarith only [h.mid,h.budget,hh,h1,h2]

def entry (v : ι → E) (i j : ι) : ℝ := if i=j then 0 else 1-4*⟪v i,v j⟫^2

def deficit (t : ℝ) := max 0 (-t)

lemma deficit_nonneg (t : ℝ) : 0 ≤ deficit t := le_max_left ..

lemma Lines.deficit_entry (h : Lines L v m a d)
    (i : ι) (hi : i ∈ L) (j : ι) (hj : j ∈ L) :
    0.997 * deficit (entry v i j) ≤ 4.016 * debt m d i j ∧
    deficit (entry v i j) ≤ 0.017 := by
  by_cases he : i=j
  · subst j
    norm_num [debt,deficit,entry]
  obtain ⟨hc,hl⟩ := h.line_cap hi hj he
  rw [entry,if_neg he,deficit]
  have hsq := sq_abs ⟪v i,v j⟫
  have hm : 0 ≤ debt m d i j := le_trans
    (mul_nonneg (by norm_num) (le_max_left _ _)) hc
  constructor
  · rcases le_total |⟪v i,v j⟫| (1/2) with hh|hh
    · have h1 : 0 ≤ 1 - 4 * ⟪v i,v j⟫ ^ 2 := by nlinarith [abs_nonneg ⟪v i,v j⟫]
      rw [max_eq_left (neg_nonpos.mpr h1)]
      linarith
    rw [max_eq_right (sub_nonneg.mpr hh)] at hc
    have h1 : 1 - 4 * ⟪v i,v j⟫ ^ 2 ≤ 0 := by nlinarith
    rw [max_eq_right (neg_nonneg.mpr h1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl.le)]
  exact max_le (by norm_num) (by nlinarith [abs_nonneg ⟪v i,v j⟫])

lemma Lines.deficit_total (h : Lines L v m a d) :
    double L (fun i j => deficit (entry v i j)) < 0.234 ∧
    double L (fun i j => deficit (entry v i j)^2) < 0.004 := by
  have h1 := double_mono (L := L)
    (f := fun i j => 0.997 * deficit (entry v i j))
    (g := fun i j => 4.016 * debt m d i j)
    (fun i hi j hj => (h.deficit_entry i hi j hj).1)
  have h2 := double_mono (L := L)
    (f := fun i j => deficit (entry v i j)^2)
    (g := fun i j => 0.017 * deficit (entry v i j))
    (fun i hi j hj => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (h.deficit_entry i hi j hj).2 (deficit_nonneg _))
  have h3 := h.budget_total
  simp only [double,← mul_sum] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

#print axioms Lines.deficit_total
end D4.Pin
