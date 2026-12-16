import LineCov

/-! # Rounding the twelve-line matrix to a cubic graph
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset

variable {ι : Type*} [DecidableEq ι] {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}

def smooth (x : ℝ) := max 0 (x*(1-x))
def adj (x : ℝ) := if 1/2 < x then (1:ℝ) else 0

lemma smooth_nonneg (x : ℝ) : 0 ≤ smooth x := le_max_left ..

lemma smooth_eq {x : ℝ} (hx : x ≤ 1) :
    smooth x = x-x^2 + deficit x + deficit x^2 := by
  rcases le_total 0 x with hp | hn
  · rw [smooth,max_eq_right (mul_nonneg hp (sub_nonneg.mpr hx)),deficit,
      max_eq_left (neg_nonpos.mpr hp)]
    ring
  rw [smooth,max_eq_left (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hx)),
      deficit,max_eq_right (neg_nonneg.mpr hn)]
  ring

def T (L : Finset ι) (v : ι → E) := double L (fun i j => smooth (entry v i j))

lemma Lines.funds (h : Lines L v m a d) : Y L v + H L v + T L v < 0.238 := by
  obtain ⟨hn,hz⟩ := h.deficit_total
  have he : T L v = double L (fun i j =>
      entry v i j-(entry v i j)^2 + deficit (entry v i j) + deficit (entry v i j)^2) :=
    double_eq fun i _ j _ => smooth_eq (entry_top v i j)
  simp only [double,T,H,Y,sum_add_distrib,sum_sub_distrib] at hn hz he ⊢
  linarith

lemma T_nonneg (L : Finset ι) (v : ι → E) : 0 ≤ T L v :=
  double_nonneg fun _ _ _ _ => smooth_nonneg _

lemma offdiag_total {w : ι → ι → ℝ} {i : ι} (hi : i ∈ L)
    (hs : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0)
    (hn : ∀ i j, 0 ≤ w i j) :
    2 * (∑ j ∈ L, w i j) ≤ double L w := by
  have h : ∑ j ∈ L, w j i ≤ ∑ j ∈ L.erase i, ∑ k ∈ L, w j k := by
    rw [← add_sum_erase _ _ hi,hd,zero_add]
    exact sum_le_sum fun j _ => single_le_sum (fun k _ => hn j k) hi
  rw [double,← add_sum_erase L (fun j => ∑ k ∈ L, w j k) hi,two_mul]
  apply add_le_add_right
  exact (sum_congr rfl (fun j _ => hs i j)).trans_le h

lemma adj_error {x : ℝ} (hx : x ≤ 1) :
    |adj x-x| ≤ 2*smooth x + deficit x := by
  unfold adj
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    nlinarith [le_max_right 0 (x*(1-x)),deficit_nonneg x,
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hx),
      show smooth x = max 0 (x*(1-x)) from rfl]
  rename_i h
  rcases le_total 0 x with hp | hp
  · rw [zero_sub,abs_neg,abs_of_nonneg hp]
    nlinarith [le_max_right 0 (x*(1-x)),deficit_nonneg x,
      mul_nonneg hp (sub_nonneg.mpr (le_of_not_gt h)),
      show smooth x = max 0 (x*(1-x)) from rfl]
  rw [zero_sub,abs_of_nonneg (neg_nonneg.mpr hp),deficit,max_eq_right (neg_nonneg.mpr hp)]
  linarith [smooth_nonneg x]

def edge (v : ι → E) (i j : ι) := adj (entry v i j)

lemma edge_symm (v : ι → E) (i j : ι) : edge v i j = edge v j i :=
  congrArg adj (entry_symm v i j)
lemma edge_diag (v : ι → E) (i : ι) : edge v i i = 0 := by
  norm_num [edge,entry_diag,adj]
def neighbors (L : Finset ι) (v : ι → E) (i : ι) := L.filter fun j => 1/2 < entry v i j

lemma count_edges (L : Finset ι) (v : ι → E) (i : ι) :
    (∑ j ∈ L, edge v i j) = (neighbors L v i).card := by
  unfold neighbors edge adj
  rw [← sum_filter]
  simp

lemma Lines.degree_error (h : Lines L v m a d) {i : ι} (hi : i ∈ L) :
    |(∑ j ∈ L, edge v i j) - ∑ j ∈ L, entry v i j| ≤ T L v + 0.117 := by
  have hs : 2 * (∑ j ∈ L, smooth (entry v i j)) ≤ T L v :=
    offdiag_total (w := fun i j => smooth (entry v i j)) hi
      (fun i j => congrArg smooth (entry_symm v i j)) (by simp [entry_diag,smooth])
      (fun _ _ => smooth_nonneg _)
  have hn := offdiag_total (w := fun i j => deficit (entry v i j)) hi
    (fun i j => congrArg deficit (entry_symm v i j)) (by simp [entry_diag,deficit])
    (fun _ _ => deficit_nonneg _)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun j _ => adj_error (entry_top v i j))).trans ?_
  rw [sum_add_distrib,← mul_sum]
  linarith only [hs,hn,h.deficit_total.1]

lemma Lines.degree (h : Lines L v m a d) {i : ι} (hi : i ∈ L) :
    (neighbors L v i).card = 3 := by
  have he := h.degree_error hi
  rw [count_edges] at he
  have h1 := h.funds
  have h2 := h.row_bound hi
  have h3 := h.H_nonneg
  have h4 := h.Y_nonneg
  have h5 := T_nonneg L v
  have hp : 0 < 0.645 + Y L v := by linarith
  have hx : 3 * Y L v < (0.645 + Y L v)^2 := by nlinarith
  have hl : |3 - ∑ j ∈ L, entry v i j| < 0.645 + Y L v := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hp.le,sq_abs]
    exact h2.trans_lt hx
  obtain ⟨ha,hb⟩ := abs_lt.mp hl
  obtain ⟨hc,hd⟩ := abs_le.mp he
  have cl : 2 < (neighbors L v i).card := by
    exact_mod_cast (show (2:ℝ) < (neighbors L v i).card by linarith)
  have cu : (neighbors L v i).card < 4 := by
    exact_mod_cast (show ((neighbors L v i).card:ℝ) < 4 by linarith)
  omega

#print axioms Lines.degree
end D4.Pin
