import PinBlock

/-!
# Nonnegative oriented prices, radial cost and rotation cancellation

Every singleton and edge inequality is used through the sum of a row
and its reverse. The weights need only be nonnegative and invariant under
independent reversal of either argument.
Paper: the tangent inequality, `pair:tangent`.
-/
noncomputable section
namespace D4.Pin.Finite
open D4.Rigidity Finset
open scoped RealInnerProductSpace

abbrev D := I × H

def rev (d : D) : D := (near d.1 d.2, back d.1 d.2)
def coeff (d e : D) : ℝ := price d.1 d.2 e.1 e.2

lemma rev_rev : Function.Involutive rev := by
  rintro ⟨i,h⟩
  exact Prod.ext (reverse_ok i h).1 (reverse_ok i h).2

lemma single_comm (x y : I) : single x y = single y x := by
  unfold single
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

lemma pair_left (x y u w : I) : pair x y u w = pair y x u w := by
  unfold pair
  rw [single_comm x y]
  congr 1 <;> ring

lemma pair_right (x y u w : I) : pair x y u w = pair x y w u := by
  unfold pair
  rw [single_comm u w]
  congr 1 <;> ring

lemma first (d e : D) : coeff (rev d) e = coeff d e := by
  simp only [coeff,price,rev,(reverse_ok d.1 d.2).1]
  rw [pair_left]

lemma second (d e : D) : coeff d (rev e) = coeff d e := by
  simp only [coeff,price,rev,(reverse_ok e.1 e.2).1]
  rw [pair_right]

lemma weighted_pos {f g : D → ℝ} (hf : ∀ d, 0 ≤ f d) (hs : ∀ d, f (rev d) = f d)
    (hg : ∀ d, 0 ≤ g d + g (rev d)) : 0 ≤ ∑ d, f d * g d := by
  have he := Equiv.sum_comp (rev_rev.toPerm rev) (fun d => f d * g d)
  change (∑ d, f (rev d) * g (rev d)) = ∑ d, f d * g d at he
  simp_rw [hs] at he
  have hn := sum_nonneg (s := univ) (fun d _ => mul_nonneg (hf d) (hg d))
  simp only [mul_add,sum_add_distrib,he] at hn
  linarith

lemma prices_pos {g : D → ℝ} (hg : ∀ d, 0 ≤ g d + g (rev d)) :
    0 ≤ ∑ d, ∑ e, coeff d e * g d * g e := by
  let f (d : D) := ∑ e, coeff d e * g e
  have hf (d : D) : 0 ≤ f d := weighted_pos
    (f := coeff d) (fun _ => Nat.cast_nonneg _) (second d) hg
  have hs (d : D) : f (rev d) = f d :=
    sum_congr rfl fun e _ => by rw [first]
  refine (weighted_pos hf hs hg).trans_eq ?_
  refine sum_congr rfl fun d _ => ?_
  rw [show f d = ∑ e, coeff d e * g e from rfl, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

lemma prices_by_site {g : D → ℝ} (hg : ∀ d, 0 ≤ g d + g (rev d)) :
    0 ≤ ∑ i, ∑ j, ∑ h, ∑ k, (price i h j k : ℝ) * g (i,h) * g (j,k) := by
  refine (prices_pos hg).trans_eq ?_
  simp only [D,Fintype.sum_prod_type,coeff]
  exact sum_congr rfl fun _ _ => sum_comm

lemma radial_cost (i j : I) :
    (cost i j : ℝ) ≤ 204 + (if anti i = j then 76 else 0) -
      (if i=j then 116 else 0) := by
  unfold cost
  split_ifs <;> norm_num

lemma radial_product {η : I → ℝ} :
    (∑ i, η i * η (anti i)) ≤ ∑ i, (η i)^2 := by
  have he := Equiv.sum_comp ((show Function.Involutive anti from reverse_anti).toPerm anti)
    (fun i => (η i)^2)
  change (∑ i, (η (anti i))^2) = ∑ i, (η i)^2 at he
  have h := sum_nonneg (s := univ) (fun i _ => sq_nonneg (η i - η (anti i)))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,he] at h
  linarith

lemma radial_total {η : I → ℝ} (hn : ∀ i, 0 ≤ η i) :
    (∑ i, ∑ j, (cost i j : ℝ) * η i * η j) ≤ 204 * (∑ i, η i)^2 := by
  have hi (i : I) :
      (∑ j, (cost i j : ℝ) * η i * η j) ≤
      204 * (∑ j, η i * η j) + 76 * (η i * η (anti i)) - 116 * (η i)^2 := by
    have h := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (radial_cost i j) (hn i)) (hn j))
    refine h.trans_eq ?_
    simp only [sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,sum_ite_eq,
      mem_univ,if_true,mul_assoc,← mul_sum]
    ring
  have h := sum_le_sum (s := univ) (fun i _ => hi i)
  have he : (∑ i, ∑ j, η i * η j) = (∑ i, η i)^2 := by rw [sq,sum_mul]; simp_rw [mul_sum]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  have hp := sum_nonneg (s := univ) (fun i _ => sq_nonneg (η i))
  simp_rw [← mul_sum] at he
  linarith [radial_product (η := η)]

lemma stationary_zero (p : I → E)
    (hs : ∀ a b : C, (∑ i, p i a * root i b) = ∑ i, p i b * root i a) :
    (∑ i, ∑ j, (⟪root i,root j⟫ * ⟪p i,p j⟫ - ⟪root j,p i⟫ * ⟪root i,p j⟫)) = 0 := by
  have hi (i j : I) :
      ⟪root i,root j⟫ * ⟪p i,p j⟫ - ⟪root j,p i⟫ * ⟪root i,p j⟫ =
      ∑ a : C, ∑ b : C, ((p i a * root i b) * (p j a * root j b) -
        (p i a * root i b) * (p j b * root j a)) := by
    rw [mul_comm ⟪root i,root j⟫]
    simp only [dot_real,sum_mul,mul_sum,← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  simp_rw [hi]
  rw [sum4_swap]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hs a b,sub_self]

#print axioms prices_by_site
#print axioms radial_total
#print axioms stationary_zero

end D4.Pin.Finite
