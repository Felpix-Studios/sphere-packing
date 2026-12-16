import CountBase
import CountExpansion

/-! # One omitted direction

A single-site lower bound for 𝓜 = ∑_{i,k ∈ P} ∑_j μ_j P_j(t_ik), the energy
of the 24 inner directions (`harm P t kernel`). Let e be an omitted direction
with t_ie ≤ u for all i ∈ P, and let φ = ∑_{j=1}^5 φ_j P_j satisfy φ ≤ -1 on
[-1, u]. Then 576 ≤ W 𝓜 with W = ∑_j φ_j²/μ_j. The proof is positivity of
the Gram matrix of the 25 directions in each degree, then Cauchy-Schwarz.
Case A of the return to exact mass (`bottom`) uses this bound. -/
noncomputable section
namespace D4
namespace Short
open Finset

/-- The five prices μ_1, ..., μ_5 of `kernel = ∑_j μ_j P_j`. -/
def μ₁ : ℝ := 7636774326155519/576460752303423488
def μ₂ : ℝ := 1332883534079027/36028797018963968
def μ₃ : ℝ := 4661735095876931/144115188075855872
def μ₄ : ℝ := 2449687917271515/72057594037927936
def μ₅ : ℝ := 8156984935013927/576460752303423488

/-- The test φ(x) = ∑_{j=1}^5 φ_j P_j(x). -/
def test5 (a b c d f x : ℝ) : ℝ :=
  a*zonal 1 x + b*zonal 2 x + c*zonal 3 x + d*zonal 4 x + f*zonal 5 x

/-- The price W = ∑_j φ_j²/μ_j of the test. -/
def weight5 (a b c d f : ℝ) : ℝ :=
  a^2/μ₁ + b^2/μ₂ + c^2/μ₃ + d^2/μ₄ + f^2/μ₅

variable {ι : Type*}

/-- The single-site bound at an omitted direction e: every test φ with
    φ ≤ -1 on [-1, u], where u bounds all t_ie, gives 576 ≤ W 𝓜. -/
def Single (P : Finset ι) (t : ι → ι → ℝ) (e : ι) : Prop :=
  ∀ a b c d f u : ℝ, (∀ x, -1 ≤ x → x ≤ u → test5 a b c d f x ≤ -1) →
    (∀ i ∈ P, t i e ≤ u) → 576 ≤ weight5 a b c d f * harm P t kernel

theorem weightNonneg (a b c d f : ℝ) : 0 ≤ weight5 a b c d f := by
  unfold weight5 μ₁ μ₂ μ₃ μ₄ μ₅
  positivity

/-- `kernel` in the basis P_1, ..., P_5. -/
theorem kernelZonal (x : ℝ) : kernel x =
    μ₁*zonal 1 x + μ₂*zonal 2 x + μ₃*zonal 3 x + μ₄*zonal 4 x + μ₅*zonal 5 x := by
  simp only [kernel, zonal, U_one, U2, U3, U4, U5, μ₁, μ₂, μ₃, μ₄, μ₅]
  push_cast
  ring

theorem harmKernel (P : Finset ι) (t : ι → ι → ℝ) : harm P t kernel =
    μ₁*harm P t (zonal 1) + μ₂*harm P t (zonal 2) + μ₃*harm P t (zonal 3) +
    μ₄*harm P t (zonal 4) + μ₅*harm P t (zonal 5) := by
  simp only [harm, kernelZonal, sum_add_distrib, mul_sum]

variable [DecidableEq ι] {S P Q : Finset ι} {t : ι → ι → ℝ}

/-- Positivity of the Gram matrices passes to subsets. -/
theorem positiveOn (p : Positive S t) {T : Finset ι} (s : T ⊆ S) : Positive T t := by
  intro n a
  have g := p n (fun i => if i ∈ T then a i else 0)
  have eq (f : ι → ℝ) : (∑ i ∈ S, if i ∈ T then f i else 0) = ∑ i ∈ T, f i := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr s]
  simpa only [ite_mul,mul_ite,zero_mul,mul_zero,eq,sum_ite_irrel,sum_const_zero] using g

/-- Positivity in degree n for the inner directions and c times e:
    0 ≤ ∑_{i,k ∈ P} P_n(t_ik) + 2c ∑_{i ∈ P} P_n(t_ie) + c². -/
theorem pairPos (pos : Positive S t) (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (diag : ∀ i ∈ S, t i i = 1) (sub : P ⊆ S) {e : ι} (he : e ∈ S) (ne : e ∉ P)
    (n : ℕ) (c : ℝ) :
    0 ≤ harm P t (zonal n) + 2*c*(∑ i ∈ P, zonal n (t i e)) + c^2 := by
  let a : ι → ℝ := fun i => if i = e then c else 1
  have g := positiveOn pos (insert_subset he sub) n a
  simp only [sum_insert ne] at g
  have ae : a e = c := by simp [a]
  have aP : ∀ i ∈ P, a i = 1 := fun i hi => by
    have : i ≠ e := fun h => ne (h ▸ hi)
    simp [a, this]
  have z1 : (∑ j ∈ P, a e * a j * zonal n (t e j)) = c * ∑ i ∈ P, zonal n (t i e) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [ae, aP j hj, sym e he j (sub hj)]; ring
  have z2 : (∑ i ∈ P, (a i * a e * zonal n (t i e) + ∑ j ∈ P, a i * a j * zonal n (t i j))) =
      c * (∑ i ∈ P, zonal n (t i e)) + harm P t (zonal n) := by
    rw [harm, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [aP i hi, ae]
    congr 1
    · ring
    · exact sum_congr rfl fun j hj => by rw [aP j hj]; ring
  have z3 : a e * a e * zonal n (t e e) = c^2 := by
    rw [ae, diag e he, zonal_diag]; ring
  rw [z1, z2, z3] at g
  linarith only [g]

omit [DecidableEq ι] in
theorem testSum (a b c d f : ℝ) (P : Finset ι) (t : ι → ι → ℝ) (e : ι) :
    (∑ i ∈ P, test5 a b c d f (t i e)) =
      a*(∑ i ∈ P, zonal 1 (t i e)) + b*(∑ i ∈ P, zonal 2 (t i e)) +
      c*(∑ i ∈ P, zonal 3 (t i e)) + d*(∑ i ∈ P, zonal 4 (t i e)) +
      f*(∑ i ∈ P, zonal 5 (t i e)) := by
  simp only [test5, sum_add_distrib, mul_sum]

/-- The single-site bound holds at every omitted direction of a star with
    positive Gram matrices, 24 inner directions and cosines at least -1. -/
theorem single (pos : Positive S t) (sym : ∀ i ∈ S, ∀ j ∈ S, t i j = t j i)
    (diag : ∀ i ∈ S, t i i = 1) (lo : ∀ i ∈ S, ∀ j ∈ S, -1 ≤ t i j)
    (part : P ∪ Q = S) (dis : Disjoint P Q) (n : P.card = 24) :
    ∀ e ∈ Q, Single P t e := by
  intro e he a b c d f u poly cap
  have sub : P ⊆ S := part ▸ subset_union_left
  have eS : e ∈ S := part ▸ mem_union_right _ he
  have ne : e ∉ P := fun h => disjoint_left.mp dis h he
  have tst : (∑ i ∈ P, test5 a b c d f (t i e)) ≤ ∑ _i ∈ P, (-1:ℝ) :=
    sum_le_sum fun i hi => poly _ (lo i (sub hi) e eS) (cap i hi)
  rw [sum_const, n] at tst
  norm_num at tst
  rw [testSum] at tst
  have m1 : (0:ℝ) < μ₁ := by norm_num [μ₁]
  have m2 : (0:ℝ) < μ₂ := by norm_num [μ₂]
  have m3 : (0:ℝ) < μ₃ := by norm_num [μ₃]
  have m4 : (0:ℝ) < μ₄ := by norm_num [μ₄]
  have m5 : (0:ℝ) < μ₅ := by norm_num [μ₅]
  -- For every multiplier λ ≥ 0: 0 ≤ M - 48 λ + λ² W.
  have key (l : ℝ) (lp : 0 ≤ l) :
      0 ≤ harm P t kernel - 48*l + l^2*weight5 a b c d f := by
    have p1 := mul_nonneg m1.le (pairPos pos sym diag sub eS ne 1 (l*a/μ₁))
    have p2 := mul_nonneg m2.le (pairPos pos sym diag sub eS ne 2 (l*b/μ₂))
    have p3 := mul_nonneg m3.le (pairPos pos sym diag sub eS ne 3 (l*c/μ₃))
    have p4 := mul_nonneg m4.le (pairPos pos sym diag sub eS ne 4 (l*d/μ₄))
    have p5 := mul_nonneg m5.le (pairPos pos sym diag sub eS ne 5 (l*f/μ₅))
    have e1 : ∀ (μ y H Z : ℝ), 0 < μ →
        μ*(H + 2*(l*y/μ)*Z + (l*y/μ)^2) = μ*H + 2*l*(y*Z) + l^2*(y^2/μ) := by
      intro μ y H Z hμ
      field_simp
    rw [e1 _ _ _ _ m1] at p1
    rw [e1 _ _ _ _ m2] at p2
    rw [e1 _ _ _ _ m3] at p3
    rw [e1 _ _ _ _ m4] at p4
    rw [e1 _ _ _ _ m5] at p5
    have t2 := mul_le_mul_of_nonneg_left tst (show 0 ≤ 2*l by linarith)
    rw [harmKernel]
    unfold weight5
    linarith only [p1, p2, p3, p4, p5, t2]
  set W := weight5 a b c d f
  set M := harm P t kernel
  have W0 : 0 ≤ W := weightNonneg a b c d f
  rcases W0.eq_or_lt with z|wp
  · have k := key ((|M|+1)/48) (by positivity)
    rw [← z] at k
    linarith only [k, le_abs_self M]
  · have k := key (24/W) (by positivity)
    have e : W*(M - 48*(24/W) + (24/W)^2*W) = W*M - 576 := by
      field_simp
      ring
    have k2 := mul_nonneg wp.le k
    rw [e] at k2
    linarith only [k2]

#print axioms single
end Short
end D4
