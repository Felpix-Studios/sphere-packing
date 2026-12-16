import LineNorm

/-! # The polar estimate from compact alignment and reflected frames

In a best frame the matrix B of the four row vectors is symmetric.
Reflection in the hyperplane normal to z shows zᵀBz ≥ 0. As a result
‖B−I‖ ≤ ‖B²−I‖. Expanding B²−I sharpens this to the desired constant.
Paper: orthogonal alignment, `pair:polar`.
-/
noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

abbrev D := Fin 4

def std (a : D) : E := EuclideanSpace.single a 1

@[simp] lemma std_apply (i j : D) : std i j = if j=i then (1:ℝ) else 0 := by
  simp [std]

@[simp] lemma std_inner (x : E) (i : D) : ⟪x,std i⟫ = x i := by
  simp [std,EuclideanSpace.inner_single_right]

@[simp] lemma inner_std (x : E) (i : D) : ⟪std i,x⟫ = x i := by
  rw [real_inner_comm,std_inner]

def mirror (z x : E) := x - (2 * ⟪x,z⟫) • z

lemma mirror_norm {z : E} (hz : ‖z‖ = 1) (x : E) : ‖mirror z x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),mirror,norm_sub_sq_real,
      real_inner_smul_right,norm_smul,hz,Real.norm_eq_abs,mul_one,sq_abs]
  ring

def reflect {z : E} (hz : ‖z‖ = 1) : Frame :=
  asFrame (mirror z) (by
    refine ⟨⟨?_,?_⟩,mirror_norm hz⟩
    · intro x y
      rw [mirror,mirror,mirror,inner_add_left,mul_add,add_smul]
      abel
    intro t x
    rw [mirror,mirror,real_inner_smul_left,smul_sub,smul_smul]
    congr 2
    ring)

variable {B : D → E}

lemma best.sym (h : best univ B std) (i j : D) : B i j = B j i := by
  have h1 := h.stationary j i
  simp [std_apply,sum_sub_distrib,mul_ite] at h1
  exact sub_eq_zero.mp h1

lemma best.nonneg_unit (h : best univ B std) {z : E} (hz : ‖z‖ = 1) :
    0 ≤ ∑ j, ⟪B j,z⟫ * z j := by
  let F := reflect hz
  have h1 := h F
  have he (j : D) : ‖F (B j) - std j‖ ^ 2 =
      ‖B j - std j‖ ^ 2 + 4 * (⟪B j,z⟫ * z j) := by
    rw [norm_sub_sq_real,norm_sub_sq_real,F.norm_map]
    change _ - 2 * ⟪mirror z (B j),std j⟫ + _ = _
    rw [mirror,inner_sub_left,real_inner_smul_left,std_inner z]
    ring
  simp only [error,Function.comp_apply,he,sum_add_distrib,← mul_sum] at h1
  linarith

lemma best.positive (h : best univ B std) (x : E) : 0 ≤ ∑ j, ⟪B j,x⟫ * x j := by
  by_cases h0 : x = 0
  · simp [h0]
  let z := ‖x‖⁻¹ • x
  have hx := norm_pos_iff.mpr h0
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),
      inv_mul_cancel₀ hx.ne']
  have he : x = ‖x‖ • z := (smul_inv_smul₀ hx.ne' x).symm
  trans ‖x‖ ^ 2 * ∑ j, ⟪B j,z⟫ * z j
  · exact mul_nonneg (sq_nonneg _) (h.nonneg_unit hz)
  apply le_of_eq
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ⟪B j,x⟫ = ‖x‖ * ⟪B j,z⟫ := by rw [← real_inner_smul_right,← he]
  have h2 : x j = ‖x‖ * z j := congrArg (fun w : E => w j) he
  rw [h1,h2]
  ring

def gramDiff (B : D → E) (i j : D) := ⟪B i,B j⟫ - if i=j then 1 else 0
def shift (B : D → E) (i : D) := B i - std i

lemma best.linear (h : best univ B std) (i j : D) :
    gramDiff B i j = ⟪B j,shift B i⟫ + shift B i j := by
  rw [gramDiff,shift,inner_sub_right,std_inner,PiLp.sub_apply,std_apply,
    real_inner_comm (B i) (B j),h.sym i j]
  by_cases hi : i=j <;> simp [hi,Ne.symm]

lemma best.rough (h : best univ B std) : error univ B std ≤ sqnorm univ (gramDiff B) := by
  unfold error sqnorm double
  refine sum_le_sum fun i _ => ?_
  change ‖shift B i‖ ^ 2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 := h.positive (shift B i)
  have h2 : 0 ≤ ∑ j, ⟪B j,shift B i⟫^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [h.linear,add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith

#print axioms best.rough
end D4.Pin
