import PinPositive

/-!
# Exact tangent inequality on the 24 integer D4 roots

The kernel-checked price blocks imply the estimate with constant 17/8.
We use the weaker 9/4 interface in PinDirect.
Paper: the tangent inequality, `pair:tangent`.
-/

noncomputable section
namespace D4.Pin.Finite
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {p z : I → E} {η : I → ℝ}

lemma row_positive (ho : ∀ i, ⟪root i,p i⟫ = 0) (hn : ∀ i, 0 ≤ η i)
    (hc : ∀ i j, dot i j = 1 →
      ⟪root j,p i⟫ + ⟪root i,p j⟫ ≤ η i + η j) (d : D) :
    0 ≤ value d.1 d.2 (p d.1) (η d.1) +
      value (rev d).1 (rev d).2 (p (rev d).1) (η (rev d).1) := by
  obtain ⟨i,h⟩ := d
  simp only [rev, value_eq _ _ _ _ (ho _), (reverse_ok i h).1]
  rcases edge_ok i h with he | he
  · rw [he,ho]
    linarith [hn i]
  linarith [hc _ _ he]

lemma ambient_bound (ho : ∀ i, ⟪root i,p i⟫ = 0) (hn : ∀ i, 0 ≤ η i)
    (hs : ∀ a b : C, (∑ i, p i a * root i b) = ∑ i, p i b * root i a)
    (hc : ∀ i j, dot i j = 1 →
      ⟪root j,p i⟫ + ⟪root i,p j⟫ ≤ η i + η j) :
    192 * (∑ i, ‖p i‖^2) ≤ 816 * (∑ i, η i)^2 := by
  have h := prices_by_site (g := fun d => value d.1 d.2 (p d.1) (η d.1))
    (row_positive ho hn hc)
  have hh (i j : I) := block_contribution i j (p i) (p j) (η i) (η j) (ho j)
  simp_rw [hh] at h
  have hz := stationary_zero p hs
  have he : (∑ i, ∑ j, 4 * (cost i j : ℝ) * η i * η j) =
      4 * (∑ i, ∑ j, (cost i j : ℝ) * η i * η j) := by
    simp_rw [mul_assoc,← mul_sum]
  have hd : (∑ i, ∑ j, if i=j then 192 * ⟪p i,p j⟫ else 0) = 192 * (∑ i, ‖p i‖^2) := by
    simp only [sum_ite_eq,mem_univ,if_true,real_inner_self_eq_norm_sq,← mul_sum]
  simp only [sum_sub_distrib,sum_add_distrib, ← mul_sum] at h hz
  linarith only [h,hz,hd,he,radial_total hn]

lemma scaled_dot (x : E) (i : I) :
    ⟪root i, Real.sqrt 2 • x⟫ = 2 * ⟪unitRoot i, x⟫ := by
  rw [unitRoot,real_inner_smul_left,real_inner_smul_right]
  ring

lemma scaled_product (x : E) (i : I) (a b : C) :
    (Real.sqrt 2 • x) a * root i b = 2 * (x a * unitRoot i b) := by
  simp only [unitRoot,PiLp.smul_apply,smul_eq_mul]
  ring

theorem indexed_bound (ho : ∀ i, ⟪z i,unitRoot i⟫ = 0) (hn : ∀ i, 0 ≤ η i)
    (hs : stationary univ z unitRoot)
    (hc : ∀ i j, i ≠ j → ⟪unitRoot i,unitRoot j⟫ = 1/2 →
      2 * (⟪z i,unitRoot j⟫ + ⟪unitRoot i,z j⟫) ≤ η i + η j) :
    8 * (∑ i, ‖z i‖^2) ≤ 17 * (∑ i, η i)^2 := by
  let p := fun i => Real.sqrt 2 • z i
  have hp : ∀ i, ⟪root i,p i⟫ = 0 := by
    intro i
    dsimp [p]
    rw [scaled_dot,real_inner_comm,ho,mul_zero]
  have hr (a b : C) : (∑ i, p i a * root i b) = ∑ i, p i b * root i a := by
    have h := hs a b
    rw [sum_sub_distrib,sub_eq_zero] at h
    simp only [p,scaled_product,← mul_sum,h]
  have he (i j : I) (h : dot i j = 1) :
      ⟪root j,p i⟫ + ⟪root i,p j⟫ ≤ η i + η j := by
    have ne : i ≠ j := by
      rintro rfl
      rw [length_two] at h
      norm_num at h
    have e : ⟪unitRoot i,unitRoot j⟫ = 1/2 := by rw [unit_dot,h]; norm_num
    dsimp [p]
    rw [scaled_dot,scaled_dot,← mul_add,real_inner_comm (z i) (unitRoot j)]
    exact hc i j ne e
  have h := ambient_bound hp hn hr he
  have hnorm (i : I) : ‖p i‖ ^ 2 = 2 * ‖z i‖^2 := by
    rw [show p i = Real.sqrt 2 • z i from rfl,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,sqrt2_sq]
  simp_rw [hnorm,← mul_sum] at h
  linarith

variable {ι : Type*} {P : Finset ι} {v : ι → E}

lemma enumerate (hc : P.card = 24) (hv : Reference P v) :
    ∃ g : I → ι, Function.Injective g ∧ (∀ i, g i ∈ P) ∧
      (∀ i, v (g i) = unitRoot i) ∧
      ∀ f : ι → ℝ, (∑ i ∈ P, f i) = ∑ i, f (g i) := by
  classical
  have hx (i : I) : ∃ j ∈ P, v j = unitRoot i := by
    have h2 : ‖(2:ℝ) • unitRoot i‖ = 2 := by
      rw [norm_smul,unit_norm,Real.norm_eq_abs]; norm_num
    obtain ⟨j,hj,he⟩ := (hv.shell _ h2).mpr (unit_scaled i)
    exact ⟨j,hj,(smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)) he⟩
  choose g hg hgv using hx
  have hgi : Function.Injective g := by
    intro i j he
    exact unit_injective (by rw [← hgv,he,hgv])
  have he : univ.image g = P := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hg i
    rw [card_image_of_injective _ hgi,hc]
    simp [I]
  refine ⟨g,hgi,hg,hgv,fun f => ?_⟩
  rw [← he,sum_image hgi.injOn]

theorem tangent_law (ι : Type*) : TangentLaw ι := by
  intro P v hc hv t η ho hs hn he
  obtain ⟨g,hg,hm,hv',hSum⟩ := enumerate hc hv
  have ortho (i : I) : ⟪t (g i),unitRoot i⟫ = 0 := by
    rw [← hv']
    exact ho _ (hm i)
  have stat : stationary univ (t ∘ g) unitRoot := by
    intro a b
    have h := hs a b
    rw [hSum] at h
    simpa only [Function.comp_apply,hv'] using h
  have edges (i j : I) (hne : i ≠ j) (hd : ⟪unitRoot i,unitRoot j⟫ = 1/2) :
      2 * (⟪t (g i),unitRoot j⟫ + ⟪unitRoot i,t (g j)⟫) ≤ η (g i) + η (g j) := by
    rw [← hv',← hv'] at hd ⊢
    exact he _ (hm i) _ (hm j) (hg.ne hne) hd
  have hb := indexed_bound (z := t ∘ g) (η := η ∘ g) ortho (fun i => hn _ (hm i)) stat edges
  rw [hSum,hSum η]
  simp only [Function.comp_apply] at hb
  linarith [sq_nonneg (∑ i, η (g i))]

#print axioms indexed_bound
#print axioms tangent_law

end D4.Pin.Finite
