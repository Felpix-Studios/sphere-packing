import LineProduct
import LineRound

/-! # Integer matrix residual after line rounding
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
variable {ι : Type*} [DecidableEq ι] {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}

def W (v : ι → E) (i j : ι) := entry v i j - edge v i j
def C (L : Finset ι) (v : ι → E) (i j : ι) :=
  comp L (G v) (W v) i j - 2 * W v i j
def defect (L : Finset ι) (v : ι → E) (i j : ι) :=
  comp L (edge v) (edge v) i j - 2 * edge v i j - if i=j then 3 else 0

lemma W_symm (v : ι → E) (i j : ι) : W v i j = W v j i := by
  rw [W,entry_symm,edge_symm]; rfl

lemma line_round_sq {x : ℝ} (hx : x ≤ 1) :
    (x - adj x)^2 ≤ smooth x + deficit x ^ 2 := by
  rw [smooth_eq hx,adj]
  split
  · rename_i h
    rw [deficit,max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)]
  rename_i h
  rcases le_total 0 x with hp|hp
  · rw [deficit,max_eq_left (neg_nonpos.mpr hp)]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr (le_of_not_gt h))]
  rw [deficit,max_eq_right (neg_nonneg.mpr hp)]
  nlinarith

lemma Lines.round_total (h : Lines L v m a d) :
    (fro L (W v))^2 < T L v + 0.004 := by
  rw [fro_sq]
  have h1 := double_mono (L := L) (f := fun i j => (W v i j)^2)
    (g := fun i j => smooth (entry v i j) + deficit (entry v i j)^2)
    (fun i _ j _ => line_round_sq (entry_top v i j))
  have h2 := h.deficit_total.2
  simp only [sqnorm,T,double,sum_add_distrib] at h1 h2 ⊢
  linarith

lemma Lines.cross (h : Lines L v m a d) :
    fro L (C L v) ≤ (2 + fro univ (res L v)) * fro L (W v) := by
  have hc := sum_le_sum (s := L) fun j _ => h.shift_bound (fun k => W v k j)
  rw [← sq_le_sq₀ (fro_nonneg ..) (mul_nonneg (by linarith [fro_nonneg univ (res L v)])
    (fro_nonneg ..)),mul_pow,fro_sq,fro_sq]
  rw [← mul_sum,sum_comm, sum_comm (s := L) (t := L) (f := fun j i => (W v i j)^2)] at hc
  exact hc

lemma defect_eq (v : ι → E) {i j : ι} (hi : i ∈ L) (hj : j ∈ L) :
    defect L v i j =
      (test L (G v) i j + C L v i j) + (C L v j i + comp L (W v) (W v) i j) := by
  have h1 : comp L (G v) (W v) j i = comp L (W v) (G v) i j := by
    exact sum_congr rfl fun k _ => by rw [G_symm v j k,W_symm v k i,mul_comm]
  have h2 :
      comp L (G v) (G v) i j + comp L (G v) (W v) i j +
      (comp L (W v) (G v) i j + comp L (W v) (W v) i j) =
      comp L (edge v) (edge v) i j - 6 * edge v i j + if i=j then 9 else 0 := by
    have he (k : ι) : G v i k * G v k j + G v i k * W v k j +
        (W v i k * G v k j + W v i k * W v k j) =
        edge v i k * edge v k j -
        (if k=j then 3 * edge v i k else 0) - (if i=k then 3 * edge v k j else 0) +
        if i=k then (if k=j then 9 else 0) else 0 := by
      unfold G W
      split_ifs <;> ring
    simp only [comp,← sum_add_distrib]
    simp_rw [he,sum_add_distrib,sum_sub_distrib,sum_ite_eq',sum_ite_eq,if_pos hi,if_pos hj]
    ring
  unfold defect test C
  rw [h1,W_symm v j i]
  unfold G W at h2 ⊢
  by_cases e : i=j
  · simp only [if_pos e] at h2 ⊢
    linarith
  simp only [if_neg e] at h2 ⊢
  linarith

lemma Lines.defect_norm (h : Lines L v m a d) : fro L (defect L v) < 3.29 := by
  let F := test L (G v)
  let B := C L v
  let Bt := fun i j => C L v j i
  let D := comp L (W v) (W v)
  have he : fro L (defect L v) ≤ fro L F + fro L B + (fro L Bt + fro L D) := by
    rw [fro_eq (fun _ hi _ hj => defect_eq v hi hj)]
    exact (fro_add L (fun i j => F i j + B i j) (fun i j => Bt i j + D i j)).trans
      (add_le_add (fro_add ..) (fro_add ..))
  have ht : fro L Bt = fro L B := fro_symm .. 
  rw [ht] at he
  let X := fro univ (res L v)
  let Y' := fro L (W v)
  have hX : 0 ≤ X := fro_nonneg ..
  have hY : 0 ≤ Y' := fro_nonneg ..
  have hx : X ^ 2 = H L v := (fro_sq ..).trans h.residual
  have hy : Y' ^ 2 < T L v + 0.004 := h.round_total
  have hs : X^2 + Y'^2 < 0.242 := by linarith [h.funds,h.Y_nonneg]
  have hsum : X+Y' < 0.7 := by nlinarith [sq_nonneg (X-Y')]
  have hu : fro L (defect L v) ≤ (4+X)*X + 2*(2+X)*Y' + Y'^2 := by
    unfold F B D at he
    unfold X Y'
    linarith only [he,h.test_bound,h.cross,comp_self_le L (W v)]
  nlinarith [pow_lt_pow_left₀ hsum (add_nonneg hX hY) (by decide : 2 ≠ 0)]

lemma Lines.small_defect (h : Lines L v m a d) : sqnorm L (defect L v) < 12 := by
  rw [← fro_sq]
  nlinarith [h.defect_norm,fro_nonneg L (defect L v)]

#print axioms Lines.small_defect
end D4.Pin
