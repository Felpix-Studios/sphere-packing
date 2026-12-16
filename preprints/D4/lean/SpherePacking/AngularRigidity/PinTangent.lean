import PinAlignment
import Dispersion

/-!
# From an aligned tangent bound to a small radial discrepancy

At exact mass and excess below 1/10000 one can use the weaker tangent
constant 9/4 and the simpler conclusion d ≤ 10 σ. The alignment threshold
is the squared discrepancy 187/1000 supplied by the twelve-line argument.
Paper: the tangent inequality, `pair:tangent`.
-/

noncomputable section
namespace D4.Pin
open D4.Rigidity Finset
open scoped RealInnerProductSpace

variable {ι : Type*} {P S Q : Finset ι} {u v : ι → E} {b : ι → ℝ}

def Tangent (P : Finset ι) (v : ι → E) : Prop :=
  ∀ (z : ι → E) (η : ι → ℝ), (∀ i ∈ P, ⟪z i, v i⟫ = 0) →
    stationary P z v → (∀ i ∈ P, 0 ≤ η i) →
    (∀ i ∈ P, ∀ j ∈ P, i ≠ j → ⟪v i, v j⟫ = 1/2 →
      2 * (⟪z i,v j⟫ + ⟪v i,z j⟫) ≤ η i + η j) →
    4 * (∑ i ∈ P, ‖z i‖ ^ 2) ≤ 9 * (∑ i ∈ P, η i) ^ 2

def proj (x y : E) := (x-y) + (‖x-y‖ ^ 2 / 2) • y

lemma diff_dot {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x-y,y⟫ = -(‖x-y‖ ^ 2 / 2) := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,hx,hy]
  ring

lemma proj_orth {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪proj x y,y⟫ = 0 := by
  rw [proj,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hy,diff_dot hx hy]
  ring

lemma proj_norm {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖proj x y‖ ^ 2 = ‖x-y‖ ^ 2 - (‖x-y‖ ^ 2)^2/4 := by
  rw [proj,norm_add_sq_real,real_inner_smul_right,diff_dot hx hy,norm_smul,hy,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x-y‖ ^ 2/2)]
  ring

lemma proj_stationary (h : stationary P u v) :
    stationary P (fun i => proj (u i) (v i)) v := by
  intro a b
  rw [← h a b]
  apply Finset.sum_congr rfl
  intro i _
  simp only [proj, PiLp.add_apply,PiLp.sub_apply, PiLp.smul_apply,smul_eq_mul]
  ring

lemma proj_edge {x y p q : E} {a b : ℝ}
    (he : ⟪p,q⟫ = 1/2) (hc : 4 * ⟪x,y⟫ ≤ a+b-2) :
    2 * (⟪proj x p,q⟫ + ⟪p,proj y q⟫) ≤
    ((a-2)+3*‖x-p‖^2)/2 + ((b-2)+3*‖y-q‖^2)/2 := by
  have hn := sq_nonneg ‖(x-p) + (y-q)‖
  rw [norm_add_sq_real,inner_sub_left,inner_sub_right,inner_sub_right,he] at hn
  rw [proj,proj,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,inner_sub_left,inner_sub_right,he]
  linarith

lemma proj_sum_lower (hu : ∀ i ∈ P, ‖u i‖ = 1) (hv : ∀ i ∈ P, ‖v i‖ = 1) :
    error P u v - (error P u v)^2/4 ≤ ∑ i ∈ P, ‖proj (u i) (v i)‖^2 := by
  have hi : ∀ i ∈ P, ‖u i - v i‖ ^ 2 ≤ error P u v :=
    fun _ h => single_le_sum (fun j _ => sq_nonneg ‖u j - v j‖) h
  have hl : ∑ i ∈ P, (‖u i-v i‖^2 - ‖u i-v i‖^2 * error P u v / 4) ≤
      ∑ i ∈ P, ‖proj (u i) (v i)‖^2 := by
    refine sum_le_sum fun i h => ?_
    rw [proj_norm (hu i h) (hv i h)]
    nlinarith [mul_le_mul_of_nonneg_left (hi i h) (sq_nonneg ‖u i - v i‖)]
  rw [sum_sub_distrib,← sum_div,← sum_mul] at hl
  unfold error at *
  linarith

/-- Only the small branch of the quadratic is possible. -/
lemma scalar_bound {e s : ℝ} (he : 0 ≤ e) (hu : e ≤ 0.187) (hs : s < 0.0001)
    (h : 4*(e-e^2/4) ≤ 9*((s+3*e)/2)^2) : e ≤ 100*s^2 := by
  have h1 : 0.09 ≤ 16 - 85*e - 54*s := by linarith
  linarith [mul_le_mul_of_nonneg_right h1 he]

def dots (u : ι → E) (i j : ι) := ⟪u i,u j⟫

variable [DecidableEq ι]

theorem aligned_error (h : Split S P Q (dots u) b) (hu : ∀ i ∈ P, ‖u i‖ = 1)
    (hv : ∀ i ∈ P, ‖v i‖ = 1) (hp : Tangent P v) (hbest : best P u v)
    (he : error P u v ≤ 0.187) (hs : sigma P b < 0.0001) :
    error P u v ≤ 100 * (sigma P b)^2 := by
  let η (i : ι) := ((rad (b i)-2)+3*‖u i-v i‖^2)/2
  let z (i : ι) := proj (u i) (v i)
  have ha : ∀ i ∈ P, 0 ≤ η i := by
    intro i hi
    exact div_nonneg (add_nonneg (h.radialCost i hi) (by positivity)) (by norm_num)
  have hm : ∑ i ∈ P, η i = (sigma P b + 3*error P u v)/2 := by
    unfold η sigma error
    rw [← sum_div,sum_add_distrib, ← Finset.mul_sum]
  have hb : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ⟪v i, v j⟫ = 1/2 →
      2 * (⟪z i,v j⟫ + ⟪v i,z j⟫) ≤ η i + η j := by
    intro i hi j hj hij he
    have hi' := h.inner i hi
    have hj' := h.inner j hj
    have hcap := h.sep i hi' j hj' hij
    apply proj_edge he
    unfold dots at hcap
    linarith only [hcap,capPair (h.radBounds i hi').1 (h.radBounds j hj').1]
  have hl := hp z η (fun i hi => proj_orth (hu i hi) (hv i hi))
    (proj_stationary hbest.stationary) ha hb
  rw [hm] at hl
  apply scalar_bound (e := error P u v) (sum_nonneg (fun j _ => sq_nonneg ‖u j - v j‖)) he hs
  unfold z at hl
  linarith only [hl,proj_sum_lower hu hv]

#print axioms aligned_error

end D4.Pin
