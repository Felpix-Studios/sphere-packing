import PinAmbient

/-!
# Contracting the checked ambient identity

Every contraction is finite. The sum over the four spatial coordinates
uses the original Euclidean inner product.
Paper: the tangent inequality, `pair:tangent`.
-/

noncomputable section
namespace D4.Pin.Finite
open D4.Rigidity Finset
open scoped RealInnerProductSpace

lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h := Finset.sum_comm (s := (univ : Finset (α × β))) (t := (univ : Finset (γ × δ)))
    (f := fun i j => f i.1 i.2 j.1 j.2)
  simpa only [Fintype.sum_prod_type] using h

lemma nine_sum (f : H → ℤ) : nine f = ∑ i, f i := by
  simp only [nine,Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
  rfl

lemma block_real (i j : I) (a b : A) :
    (target i j a b : ℝ) = ∑ h, ∑ k,
      (price i h j k : ℝ) * (col i h a : ℝ) * (col j k b : ℝ) := by
  rw [← block_ok,block]
  simp_rw [nine_sum]
  push_cast
  rfl

lemma contract_block (i j : I) (p q : E) (e f : ℝ) :
    (∑ h, ∑ k, (price i h j k : ℝ) * value i h p e * value j k q f) =
    ∑ a : A, ∑ b : A, (target i j a b : ℝ) * extend p e a * extend q f b := by
  simp_rw [block_real, sum_mul]
  rw [sum4_swap (fun a b h k => price i h j k * (col i h a : ℝ) * col j k b *
     extend p e a * extend q f b)]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  simp only [value,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma spatial (i j : I) (a b : C) :
    (target i j a.castSucc b.castSucc : ℝ) =
      8 * ((if a=b then ⟪root i,root j⟫ else 0) - root i b * root j a) -
        if i=j then 96 * ((if a=b then 2 else 0) - root i a * root i b) else 0 := by
  rw [root_dot]
  simp [target,root,a.isLt,b.isLt]

lemma contract_spatial (i j : I) (a : C) (q : E) (hq : ⟪root j,q⟫ = 0) :
    (∑ b : C, (target i j a.castSucc b.castSucc : ℝ) * q b) =
    8 * (⟪root i,root j⟫ * q a - root j a * ⟪root i,q⟫) -
    (if i=j then 192 * q a else 0) := by
  have ht (b : C) : (target i j a.castSucc b.castSucc : ℝ) * q b =
      8 * ((if a=b then ⟪root i,root j⟫ * q b else 0) - root j a * (root i b * q b)) -
        if i=j then 96 * ((if a=b then 2 * q b else 0) - root i a * (root i b * q b)) else 0 := by
    rw [spatial]
    split_ifs <;> ring
  by_cases he : i=j
  · subst j
    simp only [ht, if_true, sum_sub_distrib, ← mul_sum,sum_ite_eq,mem_univ,← dot_real,hq]
    ring
  simp only [ht,if_neg he,sub_zero,← mul_sum,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
    ← dot_real]

lemma target_left (i j : I) (a : C) : target i j a.castSucc (Fin.last 4) = 0 := by
  simp [target,a.isLt]

lemma target_right (i j : I) (a : C) : target i j (Fin.last 4) a.castSucc = 0 := by
  simp [target,a.isLt]

lemma target_last (i j : I) : target i j (Fin.last 4) (Fin.last 4) = 4 * cost i j := rfl

lemma expand_target (i j : I) (p q : E) (e f : ℝ) (hq : ⟪root j,q⟫ = 0) :
    (∑ a : A, ∑ b : A, (target i j a b : ℝ) * extend p e a * extend q f b) =
    4 * (cost i j : ℝ) * e * f +
    8 * (⟪root i,root j⟫ * ⟪p,q⟫ - ⟪root j,p⟫ * ⟪root i,q⟫) -
      if i=j then 192 * ⟪p,q⟫ else 0 := by
  have he (a : C) :
      (∑ b : A, (target i j a.castSucc b : ℝ) * extend p e a.castSucc * extend q f b) =
      8 * (⟪root i,root j⟫ * (p a * q a) - ⟪root i,q⟫ * (root j a * p a)) -
        if i=j then 192 * (p a * q a) else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [target_left,Int.cast_zero,zero_mul,add_zero,extend_cast]
    simp_rw [mul_right_comm (_ : ℝ) (p a) (q _),← sum_mul,contract_spatial i j a q hq]
    split_ifs <;> ring
  rw [Fin.sum_univ_castSucc]
  have hl :
      (∑ b : A, (target i j (Fin.last 4) b : ℝ) * extend p e (Fin.last 4) * extend q f b)
        = 4 * (cost i j : ℝ) * e * f := by
    rw [Fin.sum_univ_castSucc]
    simp only [target_last,target_right,extend_last,Int.cast_zero,zero_mul,sum_const_zero,zero_add]
    push_cast
    rfl
  rw [hl]
  by_cases hij : i=j
  · simp only [he, if_pos hij, sum_sub_distrib, ← mul_sum, ← dot_real]
    ring
  simp only [he, if_neg hij, sub_zero,sum_sub_distrib, ← mul_sum, ← dot_real]
  ring

lemma block_contribution (i j : I) (p q : E) (e f : ℝ) (hq : ⟪root j,q⟫ = 0) :
    (∑ h, ∑ k, (price i h j k : ℝ) * value i h p e * value j k q f) =
    4 * (cost i j : ℝ) * e * f +
    8 * (⟪root i,root j⟫ * ⟪p,q⟫ - ⟪root j,p⟫ * ⟪root i,q⟫) -
      if i=j then 192 * ⟪p,q⟫ else 0 :=
  (contract_block i j p q e f).trans (expand_target i j p q e f hq)

#print axioms block_contribution

end D4.Pin.Finite
