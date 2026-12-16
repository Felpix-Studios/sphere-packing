import LineLift

/-!
# Frobenius energy of the line covariance
Paper: rounding twelve lines to three cliques, `pair:lines`.
-/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι κ : Type*} {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}

lemma double_swap {s : Finset ι} {t : Finset κ} (f : ι → ι → κ → κ → ℝ) :
    double s (fun i j => double t (f i j)) =
      double t (fun a b => double s (fun i j => f i j a b)) := by
  have h := sum_comm (s := s ×ˢ s) (t := t ×ˢ t) (f := fun i j => f i.1 i.2 j.1 j.2)
  simpa only [double,sum_product] using h

lemma double_prod (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i) * (∑ j ∈ s, g j) = double s (fun i j => f i * g j) := by
  simp only [double, ← mul_sum,← sum_mul]

lemma double_sq (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 = double s (fun i j => f i * f j) := by rw [sq,double_prod]

def cov (L : Finset ι) (v : ι → E) (k l : Nine) :=
  ∑ i ∈ L, lift (v i) k * lift (v i) l

def res (L : Finset ι) (v : ι → E) (k l : Nine) :=
  cov L v k l - if k=l then 4 else 0

lemma gram_swap (s : Finset ι) (t : Finset κ) (w : ι → κ → ℝ) :
    double s (fun i j => (∑ k ∈ t, w i k * w j k)^2) =
    double t (fun k l => (∑ i ∈ s, w i k * w i l)^2) := by
  simp_rw [double_sq]
  rw [double_swap (fun i j k l => w i k * w j k * (w i l * w j l))]
  refine double_eq fun k _ l _ => double_eq fun i _ j _ => ?_
  ring

variable [DecidableEq ι]

lemma Lines.trace_cov (h : Lines L v m a d) : (∑ k, cov L v k k) = 36 := by
  unfold cov
  rw [sum_comm]
  trans ∑ _ ∈ L, (3 : ℝ)
  · refine sum_congr rfl fun i hi => ?_
    rw [← h.gram i hi i hi,G_diag]
  rw [sum_const,h.card]
  norm_num

lemma Lines.trace_sq (h : Lines L v m a d) :
    double univ (fun k l => (cov L v k l)^2) = 144 + H L v := by
  have h1 (i : ι) (hi : i ∈ L) (j : ι) (hj : j ∈ L) :
      (∑ k, lift (v i) k * lift (v j) k)^2 =
      (if i=j then 9 else 0) + (entry v i j)^2 := by
    rw [← h.gram i hi j hj]
    by_cases he : i=j
    · subst j; norm_num [G_diag,entry_diag]
    simp [G,he]
  unfold cov
  rw [← gram_swap L univ (fun i => lift (v i)), double_eq h1]
  have h2 : double L (fun i j => if i=j then (9 : ℝ) else 0) = 108 := by
    unfold double
    trans ∑ _ ∈ L, (9:ℝ)
    · exact sum_congr rfl fun i hi => by rw [sum_ite_eq,if_pos hi]
    rw [sum_const,h.card]
    norm_num
  simp only [double,sum_add_distrib,H] at h2 ⊢
  linarith

lemma Lines.residual (h : Lines L v m a d) :
    double univ (fun k l => (res L v k l)^2) = H L v := by
  have hi (k l : Nine) : (res L v k l)^2 =
      cov L v k l ^ 2 + (if k=l then 16 - 8 * cov L v k k else 0) := by
    by_cases he : k=l
    · subst l
      rw [res,if_pos rfl,if_pos rfl]; ring
    simp [res,he]
  have hs := h.trace_sq
  simp only [double,hi,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_sub_distrib,
    sum_const,nsmul_eq_mul,← mul_sum,h.trace_cov] at hs ⊢
  norm_num [Nine] at hs ⊢
  linarith

lemma Lines.H_nonneg (h : Lines L v m a d) : 0 ≤ H L v := by
  rw [← h.residual]
  exact double_nonneg fun _ _ _ _ => sq_nonneg _

#print axioms Lines.residual
end D4.Pin
