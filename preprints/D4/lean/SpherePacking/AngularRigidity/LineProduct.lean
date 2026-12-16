import LineBound

/-! # Contraction of the covariance residual on the twelve lifted rows
Paper: rounding twelve lines to three cliques, `pair:lines`. -/

noncomputable section
namespace D4.Pin
open D4.Rigidity Finset

variable {ι κ : Type*} {L : Finset ι} {v m : ι → E} {a d : ι → ℝ}

def compress (t : Finset κ) (w : ι → κ → ℝ) (f : κ → κ → ℝ) (i j : ι) :=
  ∑ b ∈ t, w j b * ∑ k ∈ t, w i k * f k b

lemma compress_bound {s : Finset ι} {t : Finset κ} {x : ℝ}
    (w : ι → κ → ℝ) (f : κ → κ → ℝ) (hp : 0 ≤ x)
    (hn : ∀ u, (∑ i ∈ s, (applyRows t w u i)^2) ≤ x * ∑ k ∈ t, u k ^ 2) :
    fro s (compress t w f) ≤ x * fro t f := by
  have hm (i : ι) :
      (∑ j ∈ s, (compress t w f i j)^2) ≤
        x * ∑ b ∈ t, (∑ k ∈ t, w i k * f k b)^2 := hn _
  have hk (b : κ) : (∑ i ∈ s, (∑ k ∈ t, w i k * f k b)^2) ≤ x * ∑ k ∈ t, (f k b)^2 :=
    hn (fun k => f k b)
  rw [← sq_le_sq₀ (fro_nonneg ..) (mul_nonneg hp (fro_nonneg ..)),mul_pow,fro_sq,fro_sq]
  have h1 := sum_le_sum (s := s) (fun i _ => hm i)
  rw [← mul_sum,sum_comm (s := s) (t := t)] at h1
  have h2 := sum_le_sum (s := t) (fun b _ => hk b)
  rw [← mul_sum,sum_comm (f := fun b k => f k b ^ 2)] at h2
  rw [sq,mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hp)

def test (L : Finset ι) (f : ι → ι → ℝ) (i j : ι) := comp L f f i j - 4 * f i j

variable [DecidableEq ι]

lemma Lines.compression (h : Lines L v m a d) {i j : ι} (hi : i ∈ L) (hj : j ∈ L) :
    test L (G v) i j = compress univ (fun i => lift (v i)) (res L v) i j := by
  let w := fun i => lift (v i)
  have he (b : Nine) : ∑ k, w i k * res L v k b =
      (∑ r ∈ L, G v i r * w r b) - 4 * w i b := by
    have hr : (∑ k, w i k * cov L v k b) = (∑ r ∈ L, G v i r * w r b) := by
      simp only [cov,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [h.gram i hi r hr,sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
    simp only [res,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,hr]
    ring
  have ht : (∑ b, w j b * (4 * w i b)) = 4 * G v i j := by
    rw [h.gram i hi j hj,mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [w]; ring
  change _ = ∑ b, w j b * ∑ k, w i k * res L v k b
  simp_rw [he,mul_sub,sum_sub_distrib,ht]
  simp only [test,comp,mul_sum]
  rw [sum_comm]
  apply congrArg (· - 4 * G v i j)
  refine sum_congr rfl fun r hr => ?_
  rw [h.gram r hr j hj,mul_sum]
  exact sum_congr rfl fun _ _ => by dsimp [w]; ring

lemma Lines.test_bound (h : Lines L v m a d) :
    fro L (test L (G v)) ≤ (4+fro univ (res L v)) * fro univ (res L v) := by
  rw [fro_eq (fun _ hi _ hj => h.compression hi hj)]
  exact compress_bound _ _ (by linarith [fro_nonneg univ (res L v)]) (cov_bound L v)

#print axioms Lines.test_bound
end D4.Pin
