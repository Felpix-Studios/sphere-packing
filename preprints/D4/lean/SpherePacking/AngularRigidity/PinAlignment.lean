import DFourRotation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp

/-!
# Best alignment of two finite families

A compactness argument chooses a best orthogonal map. In each coordinate
plane the exact maximum of a linear form on the circle gives the
infinitesimal rotation equation, without taking derivatives.
Paper: orthogonal alignment, `pair:polar`.
-/

noncomputable section
namespace D4.Pin
open D4.Rigidity
open scoped RealInnerProductSpace

def maps : Set (E → E) :=
  {f | ∀ x y, f (x+y) = f x + f y} ∩
  {f | ∀ (r : ℝ) (x : E), f (r • x) = r • f x} ∩
  {f | ∀ x, ‖f x‖ = ‖x‖}

lemma maps_compact : IsCompact maps := by
  have hclosed : IsClosed maps := by
    unfold maps
    simp_rw [Set.ofPred_forall]
    exact ((isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
  have h := isCompact_univ_pi fun x : E => isCompact_closedBall (0 : E) ‖x‖
  exact h.of_isClosed_subset hclosed fun f hf x _ =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right,hf.2])

def asFrame (f : E → E) (hf : f ∈ maps) : Frame :=
  let u : E →ₗᵢ[ℝ] E :=
    { toFun := f, map_add' := hf.1.1, map_smul' := hf.1.2, norm_map' := hf.2 }
  u.toLinearIsometryEquiv rfl

variable {ι : Type*} {P : Finset ι} {u v : ι → E}

def error (P : Finset ι) (u v : ι → E) : ℝ := ∑ i ∈ P, ‖u i - v i‖ ^ 2

def best (P : Finset ι) (u v : ι → E) : Prop :=
  ∀ F : Frame, error P u v ≤ error P (F ∘ u) v

lemma best_exists (P : Finset ι) (u v : ι → E) :
    ∃ F : Frame, error P (F ∘ u) v ≤ error P u v ∧ best P (F ∘ u) v := by
  let obj (f : E → E) := error P (f ∘ u) v
  have hobj : Continuous obj := by unfold obj error; simp only [Function.comp_apply]; fun_prop
  have hid : (id : E → E) ∈ maps :=
    ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨f,hf,hmin⟩ := maps_compact.exists_isMinOn ⟨id,hid⟩ hobj.continuousOn
  have hmin' (g : E → E) (hg : g ∈ maps) : error P (f ∘ u) v ≤ error P (g ∘ u) v :=
    hmin hg
  let F := asFrame f hf
  have hF : (F : E → E) = f := rfl
  refine ⟨F,?_,?_⟩
  · rw [hF]
    simpa only [Function.id_comp] using hmin' id hid
  · intro G
    have hg : (G ∘ f) ∈ maps :=
      ⟨⟨fun x y => (congrArg G (hf.1.1 x y)).trans (map_add G _ _),
          fun t x => (congrArg G (hf.1.2 t x)).trans (map_smul G _ _)⟩,
        fun x => (G.norm_map (f x)).trans (hf.2 x)⟩
    rw [hF]
    simpa only [Function.comp_assoc] using hmin' _ hg

def rotate (a b : Fin 4) (c s : ℝ) (x : E) : E :=
  let ea : E := EuclideanSpace.single a 1
  let eb : E := EuclideanSpace.single b 1
  x + ((c-1)*x a - s*x b) • ea + ((c-1)*x b + s*x a) • eb

lemma rotate_dot (a b : Fin 4) (c s : ℝ) (x y : E) :
    ⟪rotate a b c s x, y⟫ = ⟪x,y⟫ + (c-1)*(x a * y a + x b * y b) +
      s*(x a * y b - x b * y a) := by
  simp [rotate,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
  ring

lemma rotate_norm {a b : Fin 4} (hne : a ≠ b) {c s : ℝ} (hc : c^2+s^2=1) (x : E) :
    ‖rotate a b c s x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, rotate_dot, real_inner_comm (rotate a b c s x) x, rotate_dot]
  simp [rotate,hne,hne.symm]
  linarith [congrArg (· * (x a ^ 2 + x b ^ 2)) hc]

def plane {a b : Fin 4} (hne : a ≠ b) {c s : ℝ} (hc : c^2+s^2=1) : Frame :=
  asFrame (rotate a b c s) (by
    refine ⟨⟨?_,?_⟩,rotate_norm hne hc⟩
    · intro x y
      ext i
      simp only [rotate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    · intro t x
      ext i
      simp only [rotate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring)

lemma circle_opt {A B : ℝ} (h : ∀ c s : ℝ, c^2+s^2=1 → (c-1)*A + s*B ≤ 0) :
    B = 0 := by
  by_contra hne
  let D := Real.sqrt (A^2+B^2)
  have hp : 0 < D := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hne))
  have he : D^2 = A^2+B^2 := Real.sq_sqrt (by positivity)
  have hc : (A/D)^2 + (B/D)^2 = 1 := by
    rw [div_pow,div_pow, ← add_div, ← he, div_self (pow_ne_zero _ hp.ne')]
  have hle := h _ _ hc
  field_simp at hle
  have hlt : A < D := by nlinarith [sq_pos_of_ne_zero hne]
  nlinarith

def stationary (P : Finset ι) (u v : ι → E) : Prop :=
  ∀ a b : Fin 4, (∑ i ∈ P, ((u i) a * (v i) b - (u i) b * (v i) a)) = 0

lemma best.stationary (h : best P u v) : stationary P u v := by
  intro a b
  by_cases hab : a = b
  · subst b; simp
  apply circle_opt (A := ∑ i ∈ P, ((u i) a * (v i) a + (u i) b * (v i) b))
  intro c s he
  let F := plane hab he
  have hm := h F
  have hd (i : ι) : ‖F (u i) - v i‖ ^ 2 = ‖u i - v i‖ ^ 2 -
      2 * ((c-1)*((u i) a * (v i) a + (u i) b * (v i) b) +
      s*((u i) a * (v i) b - (u i) b * (v i) a)) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, F.norm_map]
    change _ - 2 * ⟪rotate a b c s (u i), v i⟫ + _ = _
    rw [rotate_dot]
    ring
  simp only [error, Function.comp_apply,hd,Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hm ⊢
  linarith

#print axioms best_exists
#print axioms best.stationary

end D4.Pin
