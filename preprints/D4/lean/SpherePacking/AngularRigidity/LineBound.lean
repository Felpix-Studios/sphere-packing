import LineNorm

/-! # Covariance and Gram operator bounds from real Cauchy inequalities
Paper: rounding twelve lines to three cliques, `pair:lines`. -/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} {L : Finset ι} {v m : ι → E} {a d : ι → ℝ} {x : ℝ}

lemma rankone (s : Finset ι) (u : ι → ℝ) :
    fro s (fun i j => u i * u j) = ∑ i ∈ s, (u i)^2 := by
  rw [fro,sqnorm]
  simp only [mul_pow, ← double_prod,← sq,Real.sqrt_sq (sum_nonneg fun _ _ => sq_nonneg _)]

lemma cov_bound (L : Finset ι) (v : ι → E) (u : Nine → ℝ) :
    (∑ i ∈ L, (applyRows univ (fun i => lift (v i)) u i)^2) ≤
      (4 + fro univ (res L v)) * ∑ k, u k ^ 2 := by
  let h := fun i => lift (v i)
  have h1 (k : Nine) : applyRows L (transposed h) (applyRows univ h u) k =
      (∑ l, res L v k l * u l) + 4 * u k := by
    rw [apply_twice]
    change (∑ l, cov L v k l * u l) = _
    simp only [res,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
      sub_add_cancel]
  have he := apply_flip L univ h u (applyRows univ h u)
  simp only [h1,add_mul,sum_add_distrib,sum_mul] at he
  have hc := fro_cross univ (res L v) (fun k l => u k * u l)
  rw [rankone] at hc
  have hh :
      (∑ k, ∑ l, res L v k l * u l * u k) ≤ fro univ (res L v) * ∑ k, u k ^ 2 := by
    refine le_trans (le_of_eq ?_) hc
    exact double_eq fun _ _ _ _ => by ring
  rw [add_mul,mul_sum]
  change (∑ i ∈ L, (applyRows univ h u i)^2) ≤ _
  simp only [sq,mul_assoc] at he hh ⊢
  linarith

variable [DecidableEq ι]

lemma Lines.shift_bound (h : Lines L v m a d) (u : ι → ℝ) :
    (∑ i ∈ L, (applyRows L (G v) u i - 2 * u i)^2) ≤
      (2 + fro univ (res L v))^2 * ∑ i ∈ L, u i ^ 2 := by
  let W := fun i => lift (v i)
  let z := applyRows L (transposed W) u
  let X := fro univ (res L v)
  have hn : 0 ≤ X := fro_nonneg ..
  have hm : 0 ≤ 4+X := by linarith
  have he (i : ι) (hi : i ∈ L) :
      applyRows L (G v) u i = applyRows univ W z i := by
    unfold z
    have hr := apply_twice univ L (transposed W) u i
    rw [show W = transposed (transposed W) from rfl] at hr
    exact (sum_congr rfl (fun j hj => congrArg (· * u j) (h.gram i hi j hj))).trans hr.symm
  have h1 : ∑ i ∈ L, (applyRows L (G v) u i)^2 ≤ (4+X) * ∑ k, z k ^ 2 := by
    refine le_trans (le_of_eq ?_) (cov_bound L v z)
    exact sum_congr rfl fun i hi => congrArg (· ^ 2) (he i hi)
  have h2 : (∑ i ∈ L, applyRows L (G v) u i * u i) = ∑ k, z k ^ 2 := by
    trans ∑ i ∈ L, applyRows univ W z i * u i
    · exact sum_congr rfl fun i hi => congrArg (· * u i) (he i hi)
    rw [← apply_flip]
    exact sum_congr rfl fun k _ => (sq (z k)).symm
  have h3 : ∑ k, z k ^ 2 ≤ (4+X) * ∑ i ∈ L, (u i)^2 :=
    flip_bound W hm (cov_bound L v) u
  change _ ≤ (2+X)^2 * _
  have hi (i : ι) : (applyRows L (G v) u i - 2 * u i)^2 =
      (applyRows L (G v) u i)^2 - 4 * (applyRows L (G v) u i * u i) + 4 * (u i)^2 := by ring
  simp only [hi,sum_add_distrib,sum_sub_distrib,← mul_sum,h2]
  linarith [mul_le_mul_of_nonneg_left h3 hn]

#print axioms Lines.shift_bound
end D4.Pin
