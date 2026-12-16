import CountCorners
import Count78

/-! Inequality (L): the exterior Gram inequality for a star of 24 inner
    directions, 𝓜 ≥ 3.7 ∑ d_e². Depths lie in [0, 11/200]. Two omitted
    directions satisfy the separation cap of their radii L - 4d. Two regions
    of depth ratios suffice: the strip where one ratio is at most 1/2, with
    cosine bound 3/4, and the square where both are at least 1/2, with cosine
    bound 73/100. The two ordered mixed sums each contribute −6τ per unit of
    squared depth, and the lower right block includes the diagonal. -/
noncomputable section
namespace D4
namespace Short
namespace Joint
open Finset

def mixed (z d : ℝ) := B.l z*d + B.m z*(d*(d/D))
def outer (z d e : ℝ) := d*e*B.link z (d/D) (e/D)

theorem mixedLe {z e : ℝ} (e0 : 0 ≤ e) (h : 0 < e → z ≤ R/4 - e) :
    mixed z e ≤ (-τ/4)*e^2 := by
  rcases e0.eq_or_lt with z0|hp
  · subst e
    simp [mixed]
  · have c : z-R/4 + e ≤ 0 := by linarith only [h hp]
    have low := mul_nonpos_of_nonpos_of_nonneg c
      (mul_nonneg (mul_nonneg τpos.le hp.le)
        (mul_nonneg (sq_nonneg z) (sq_nonneg (z+R/4))))
    rw [mixed,Bl,Bm]
    unfold D
    linarith only [low]

variable {ι : Type*} {P Q S T : Finset ι} {t : ι → ι → ℝ} {d : ι → ℝ}

theorem mixedSum (n : P.card = 24) (range : ∀ j ∈ T, 0 ≤ d j)
    (ok : ∀ j ∈ T, 0 < d j → ∀ i ∈ P, t i j ≤ R/4 - d j) :
    (∑ i ∈ P, ∑ j ∈ T, mixed (t i j) (d j)) ≤ -6*τ*norm2 T d := by
  calc
    _ ≤ ∑ _i ∈ P, ∑ j ∈ T, (-τ/4)*(d j)^2 :=
        sum_le_sum fun i hi => sum_le_sum fun j hj =>
          mixedLe (range j hj) fun pos => ok j hj pos i hi
    _ = _ := by
      rw [sum_const,n,nsmul_eq_mul,← Finset.mul_sum,norm2]
      push_cast
      ring

lemma scale {x : ℝ} (h : 0 ≤ x ∧ x ≤ D) : 0 ≤ x/D ∧ x/D ≤ 1 :=
  ⟨div_nonneg h.1 Dpos.le, (div_le_one Dpos).mpr h.2⟩

/-- Bilinear interpolation: a bound at the four corners of a box holds inside. -/
theorem linkBox {z x y x₀ x₁ y₀ y₁ b : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (a₀ : x₀ ≤ x) (a₁ : x ≤ x₁) (b₀ : y₀ ≤ y) (b₁ : y ≤ y₁)
    (c₀₀ : B.link z x₀ y₀ ≤ b) (c₀₁ : B.link z x₀ y₁ ≤ b)
    (c₁₀ : B.link z x₁ y₀ ≤ b) (c₁₁ : B.link z x₁ y₁ ≤ b) :
    B.link z x y ≤ b := by
  have w₀₀ := mul_le_mul_of_nonneg_left c₀₀ (mul_nonneg (sub_nonneg.2 a₁) (sub_nonneg.2 b₁))
  have w₀₁ := mul_le_mul_of_nonneg_left c₀₁ (mul_nonneg (sub_nonneg.2 a₁) (sub_nonneg.2 b₀))
  have w₁₀ := mul_le_mul_of_nonneg_left c₁₀ (mul_nonneg (sub_nonneg.2 a₀) (sub_nonneg.2 b₁))
  have w₁₁ := mul_le_mul_of_nonneg_left c₁₁ (mul_nonneg (sub_nonneg.2 a₀) (sub_nonneg.2 b₀))
  have area : 0 < (x₁-x₀)*(y₁-y₀) := mul_pos (sub_pos.2 hx) (sub_pos.2 hy)
  have key : (x₁-x₀)*(y₁-y₀)*B.link z x y ≤ (x₁-x₀)*(y₁-y₀)*b := by
    unfold Bundle.link at *
    linarith only [w₀₀,w₀₁,w₁₀,w₁₁]
  exact le_of_mul_le_mul_left key area

theorem linkSymm (z x y : ℝ) : B.link z x y = B.link z y x := by
  unfold Bundle.link
  ring

lemma radPos : 0 < R := by linarith only [radLeft]

theorem capTop : cap R R = 3/4 := by
  have den : 0 < 2*R*R := mul_pos (mul_pos (by norm_num) radPos) radPos
  unfold cap
  rw [div_eq_iff den.ne']
  nlinarith only [radSquare]

theorem capDeep : cap (R - 11/100) (R - 11/100) ≤ 73/100 := by
  have q : 0 < R - 11/100 := by linarith only [radLeft]
  have den : 0 < 2*(R - 11/100)*(R - 11/100) := mul_pos (mul_pos (by norm_num) q) q
  unfold cap
  rw [div_le_iff₀ den]
  nlinarith only [radSquare,radLeft,radRight]

/-- The cosine bound on a pair of omitted directions, by region. -/
theorem pairCap {u v z : ℝ} (u₀ : 0 ≤ u) (u₁ : u ≤ D) (v₀ : 0 ≤ v) (v₁ : v ≤ D)
    (h : z ≤ cap (R - 4*u) (R - 4*v)) :
    z ≤ 3/4 ∧ (D/2 ≤ u → D/2 ≤ v → z ≤ 73/100) := by
  unfold D at *
  have L := radLeft
  have two (w : ℝ) (w₁ : w ≤ 11/200) : 2 ≤ R - 4*w := by linarith only [L,w₁]
  have top (w : ℝ) (w₀ : 0 ≤ w) : R - 4*w ≤ R := by linarith only [w₀]
  have half (w : ℝ) (w₀ : 11/200/2 ≤ w) : R - 4*w ≤ R - 11/100 := by linarith only [w₀]
  have hR : R - 11/100 ≤ R := by linarith only
  refine ⟨?_,fun hu hv => ?_⟩
  · have m := capBoth (two u u₁) (two v v₁) (top u u₀) (top v v₀) (top v v₀) le_rfl
    rw [capTop] at m
    linarith only [h,m]
  · have m := capBoth (two u u₁) (two v v₁) (half u hu) (half v hv) (top v v₀) hR
    linarith only [h,m,capDeep]

/-- The angular kernel of two distinct omitted directions. -/
theorem linkLe {z u v : ℝ} (lo : -1 ≤ z) (u₀ : 0 ≤ u) (u₁ : u ≤ D) (v₀ : 0 ≤ v) (v₁ : v ≤ D)
    (h : z ≤ cap (R - 4*u) (R - 4*v)) :
    B.link z (u/D) (v/D) ≤ 1/100000 := by
  obtain ⟨c₀,c₁⟩ := pairCap u₀ u₁ v₀ v₁ h
  obtain ⟨x₀,x₁⟩ := scale ⟨u₀,u₁⟩
  obtain ⟨y₀,y₁⟩ := scale ⟨v₀,v₁⟩
  have low {w : ℝ} (hw : w ≤ D/2) : w/D ≤ 1/2 := by
    rw [div_le_iff₀ Dpos]; linarith only [hw]
  have high {w : ℝ} (hw : D/2 ≤ w) : 1/2 ≤ w/D := by
    rw [le_div_iff₀ Dpos]; linarith only [hw]
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  have h₁ : (1/2:ℝ) < 1 := by norm_num
  have h₂ : (0:ℝ) < 1 := by norm_num
  -- the strip: one depth ratio at most 1/2, cosine bound 3/4
  have strip {x y : ℝ} (a₀ : 0 ≤ x) (a₁ : x ≤ 1/2) (b₀ : 0 ≤ y) (b₁ : y ≤ 1) :
      B.link z x y ≤ 1/100000 :=
    linkBox h₀ h₂ a₀ a₁ b₀ b₁ (corner0 lo c₀) (corner2 lo c₀)
      (by rw [linkSymm]; exact corner1 lo c₀) (corner3 lo c₀)
  rcases le_total u (D/2) with hu|hu
  · exact strip x₀ (low hu) y₀ y₁
  rcases le_total v (D/2) with hv|hv
  · rw [linkSymm]
    exact strip y₀ (low hv) x₀ x₁
  -- the square: both depth ratios at least 1/2, cosine bound 73/100
  have s := c₁ hu hv
  have s' : z ≤ 3/4 := by linarith only [s]
  exact linkBox h₁ h₁ (high hu) x₁ (high hv) y₁ (corner4 lo s) (corner3 lo s')
    (by rw [linkSymm]; exact corner3 lo s') (corner5 lo s)

theorem outerLe [DecidableEq ι]
    (diag : ∀ i ∈ T, t i i = 1) (lo : ∀ i ∈ T, ∀ j ∈ T, -1 ≤ t i j)
    (range : ∀ i ∈ T, 0 ≤ d i ∧ d i ≤ D)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → t i j ≤ cap (R - 4*d i) (R - 4*d j))
    (i : ι) (h : i ∈ T) (j : ι) (k : j ∈ T) :
    outer (t i j) (d i) (d j) ≤ (if j=i then 3.71956*(d i)^2 else 0) +
      1/100000*(d i*d j) := by
  have nonneg := mul_nonneg (range i h).1 (range j k).1
  obtain ⟨xi,xi'⟩ := scale (range i h)
  unfold outer
  split
  · rename_i e
    subst j
    rw [diag i h]
    obtain ⟨z,o,p⟩ := diagonal
    have v := mul_le_mul_of_nonneg_left (Bundle.diag z o p xi xi') nonneg
    linarith only [v,nonneg]
  · rename_i e
    have q := linkLe (lo i h j k) (range i h).1 (range i h).2 (range j k).1 (range j k).2
      (sep i h j k (Ne.symm e))
    rw [zero_add,mul_comm (1/100000:ℝ)]
    exact mul_le_mul_of_nonneg_left q nonneg

theorem outerSum [DecidableEq ι] (diag : ∀ i ∈ T, t i i = 1)
    (lo : ∀ i ∈ T, ∀ j ∈ T, -1 ≤ t i j) (range : ∀ i ∈ T, 0 ≤ d i ∧ d i ≤ D)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → t i j ≤ cap (R - 4*d i) (R - 4*d j))
    (cnt : T.card ≤ 54) :
    (∑ i ∈ T, ∑ j ∈ T, outer (t i j) (d i) (d j)) ≤ 3.7201 * norm2 T d := by
  have v := sum_le_sum (s:=T) fun i hi' =>
    sum_le_sum (s:=T) (outerLe diag lo range sep i hi')
  have e : (∑ i ∈ T, ∑ j ∈ T, if j=i then 3.71956*(d i)^2 else 0) =
      3.71956*norm2 T d := by
    rw [norm2,mul_sum]
    exact sum_congr rfl fun i h => by simp [h]
  have f : (∑ i ∈ T, ∑ j ∈ T, 1/100000*(d i*d j)) =
      1/100000*(∑ i ∈ T, d i)^2 := by
    rw [sq,sum_mul]
    simp only [mul_sum]
  simp only [sum_add_distrib] at v
  rw [e,f] at v
  have c : (T.card:ℝ) ≤ 54 := by exact_mod_cast cnt
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have u : (∑ j ∈ T, d j)^2 ≤ 54 * norm2 T d := cs.trans (mul_le_mul_of_nonneg_right c (normNonneg T d))
  linarith only [u,v,normNonneg T d]

theorem ordered [DecidableEq ι] (dis : Disjoint P T)
    (sym : ∀ i ∈ P, ∀ j ∈ T, t i j = t j i)
    (good : B.Good (P ∪ T) t) (d : ι → ℝ) :
    0 ≤ harm P t kernel + 2*(∑ i ∈ P, ∑ j ∈ T, mixed (t i j) (d j)) +
      (∑ i ∈ T, ∑ j ∈ T, outer (t i j) (d i) (d j)) := by
  let u (i : ι) : ℝ := if i ∈ P then 1 else 0
  let v (i : ι) : ℝ := if i ∈ P then 0 else d i
  let w (i : ι) : ℝ := if i ∈ P then 0 else d i*(d i/D)
  let f (i j : ι) := B.form (t i j) (u i) (v i) (w i) (u j) (v j) (w j)
  have a : 0 ≤ ∑ i ∈ P ∪ T, ∑ j ∈ P ∪ T, f i j := good u v w
  have outside (i : ι) (hi : i ∈ T) : i ∉ P := fun h => disjoint_left.mp dis h hi
  have pp : (∑ i ∈ P, ∑ j ∈ P, f i j) = harm P t kernel := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [f,u,v,w,hi,hj,Bundle.form,Bμ]
  have pt : (∑ i ∈ P, ∑ j ∈ T, f i j) = ∑ i ∈ P, ∑ j ∈ T, mixed (t i j) (d j) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [f,u,v,w,hi,outside j hj,Bundle.form,mixed]
  have tp : (∑ i ∈ T, ∑ j ∈ P, f i j) = ∑ i ∈ P, ∑ j ∈ T, mixed (t i j) (d j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [f,u,v,w,hi,outside j hj,Bundle.form,mixed,sym i hi j hj]
  have tt : (∑ i ∈ T, ∑ j ∈ T, f i j) = ∑ i ∈ T, ∑ j ∈ T, outer (t i j) (d i) (d j) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [f,u,v,w,if_neg (outside i hi),if_neg (outside j hj),Bundle.form,outer,Bundle.link]
    ring
  simp only [sum_union dis, sum_add_distrib] at a
  rw [pp,pt,tp,tt] at a
  linarith only [a]

theorem exterior [DecidableEq ι]
    (pos : Positive S t) (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (diag : ∀ i ∈ S, t i i = 1) (lo : ∀ i ∈ S, ∀ j ∈ S, -1 ≤ t i j)
    (part : P ∪ Q = S) (dis : Disjoint P Q) (cnt : P.card = 24) :
    Exterior P Q t := by
  intro nq d range ok sep
  have ps : P ⊆ S := by rw [← part]; exact subset_union_left
  have qs : Q ⊆ S := by rw [← part]; exact subset_union_right
  have a := ordered dis (fun i h j k => sym i (ps h) j (qs k))
    ((positive pos).subset (union_subset ps qs)) d
  have dRange (j : ι) (hj : j ∈ Q) : 0 ≤ d j ∧ d j ≤ D := by
    unfold D; exact range j hj
  have b := outerSum (fun i k => diag i (qs k)) (fun i k j l => lo i (qs k) j (qs l))
    dRange sep nq
  have c := mixedSum cnt (fun j hj => (range j hj).1) ok
  unfold τ at c
  linarith only [a,b,c,normNonneg Q d]

#print axioms mixedLe
#print axioms mixedSum
#print axioms scale
#print axioms linkBox
#print axioms capTop
#print axioms capDeep
#print axioms pairCap
#print axioms linkLe
#print axioms outerLe
#print axioms outerSum
#print axioms ordered
#print axioms exterior

end Joint
end Short
end D4
