import LineCov

/-!
# Elementary vector and matrix bounds for finite rectangular arrays
Paper: rounding twelve lines to three cliques, `pair:lines`.
-/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}
  {f g : ι → ι → ℝ} {x y : ℝ}

def sqnorm (s : Finset ι) (f : ι → ι → ℝ) := double s (fun i j => f i j ^ 2)
def fro (s : Finset ι) (f : ι → ι → ℝ) := Real.sqrt (sqnorm s f)
def comp (s : Finset ι) (f g : ι → ι → ℝ) (i j : ι) := ∑ k ∈ s, f i k * g k j

lemma sqnorm_nonneg (s : Finset ι) (f : ι → ι → ℝ) : 0 ≤ sqnorm s f :=
  double_nonneg fun _ _ _ _ => sq_nonneg _

lemma fro_nonneg (s : Finset ι) (f : ι → ι → ℝ) : 0 ≤ fro s f := Real.sqrt_nonneg _

lemma fro_sq (s : Finset ι) (f : ι → ι → ℝ) : fro s f ^ 2 = sqnorm s f :=
  Real.sq_sqrt (sqnorm_nonneg s f)

lemma fro_cross (s : Finset ι) (f g : ι → ι → ℝ) :
    double s (fun i j => f i j * g i j) ≤ fro s f * fro s g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s)
    (fun a => f a.1 a.2) (fun a => g a.1 a.2)
  simpa only [fro,sqnorm,double,sum_product] using h

lemma fro_add (s : Finset ι) (f g : ι → ι → ℝ) :
    fro s (fun i j => f i j + g i j) ≤ fro s f + fro s g := by
  rw [← sq_le_sq₀ (fro_nonneg _ _) (add_nonneg (fro_nonneg _ _) (fro_nonneg _ _)),
    add_sq,fro_sq,fro_sq,fro_sq]
  have h := fro_cross s f g
  simp only [sqnorm,double,add_sq,sum_add_distrib,mul_assoc,← mul_sum] at h ⊢
  linarith

lemma fro_symm (s : Finset ι) (f : ι → ι → ℝ) :
    fro s (fun i j => f j i) = fro s f := congrArg Real.sqrt sum_comm

lemma fro_eq {f g : ι → ι → ℝ} (h : ∀ i ∈ s, ∀ j ∈ s, f i j = g i j) :
    fro s f = fro s g :=
  congrArg Real.sqrt (double_eq (fun i hi j hj => congrArg (· ^ 2) (h i hi j hj)))

lemma comp_self_le (s : Finset ι) (f : ι → ι → ℝ) : fro s (comp s f f) ≤ fro s f ^ 2 := by
  rw [fro_sq,fro]
  apply Real.sqrt_le_iff.mpr
  refine ⟨sqnorm_nonneg _ _,?_⟩
  have h1 : ∑ j ∈ s, ∑ k ∈ s, (f k j)^2 = sqnorm s f := sum_comm
  have h := double_mono (L := s)
    (f := fun i j => comp s f f i j ^ 2)
    (g := fun i j => (∑ k ∈ s, f i k ^ 2) * ∑ k ∈ s, f k j ^ 2)
    (fun i _ j _ => sum_mul_sq_le_sq_mul_sq _ _ _)
  refine h.trans_eq ?_
  rw [double]
  simp only [← mul_sum,h1,← sum_mul]
  exact (sq _).symm

def applyRows (s : Finset ι) (a : κ → ι → ℝ) (u : ι → ℝ) (j : κ) :=
  ∑ i ∈ s, a j i * u i

def transposed (a : κ → ι → ℝ) (i : ι) (j : κ) := a j i

lemma apply_flip (t : Finset κ) (s : Finset ι) (a : κ → ι → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    (∑ i ∈ s, applyRows t (transposed a) v i * u i) =
      ∑ j ∈ t, applyRows s a u j * v j := by
  simp only [applyRows,transposed,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..

lemma apply_twice (t : Finset κ) (s : Finset ι) (a : κ → ι → ℝ)
    (u : ι → ℝ) (i : ι) :
    applyRows t (transposed a) (applyRows s a u) i =
      ∑ j ∈ s, (∑ k ∈ t, a k i * a k j) * u j := by
  simp only [applyRows,transposed,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma flip_bound (a : κ → ι → ℝ) (hx : 0 ≤ x)
    (h : ∀ u, (∑ j ∈ t, (applyRows s a u j)^2) ≤ x * ∑ i ∈ s, (u i)^2) (v : κ → ℝ) :
    (∑ i ∈ s, (applyRows t (transposed a) v i)^2) ≤ x * ∑ j ∈ t, (v j)^2 := by
  let u := applyRows t (transposed a) v
  have he : (∑ i ∈ s, (u i)^2) = ∑ j ∈ t, applyRows s a u j * v j := by
    rw [← apply_flip]
    simp [u,sq]
  have hc := sum_mul_sq_le_sq_mul_sq t (applyRows s a u) v
  rw [← he] at hc
  have hl := hc.trans (mul_le_mul_of_nonneg_right (h u) (sum_nonneg fun _ _ => sq_nonneg _))
  have hu : 0 ≤ ∑ i ∈ s, (u i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  change (∑ i ∈ s, (u i)^2) ≤ _
  rcases hu.eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg hx (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_left (by linarith only [hl]) hp

#print axioms flip_bound
end D4.Pin
