import CountSingle
import AngularBase

/-! # Tools for the return to exact mass

This module serves the last analytic step of the local count, which shows
σ < .0001 (`bottom` in `Bottom`). It has no certificate data.

Notation of the paper and of Lean: `R` is L = √8, `rad x` is the radius
L - g x of a site with inward fraction x, `cap u v` is s(u, v), `sigma P b`
is σ, `loss P b` is the omitted mass D, `mass Q b` is the sum of the weights
b³ over Q, `norm2 Q b` is the sum of the b², and `harm P t kernel` is 𝓜.

* `deep σ x` is a lower bound for the depth (L/4 - s(2 + σ, rad x))₊ of an
  omitted site, with the properties that the exterior inequality needs.
* `Exterior` states inequality (L): 𝓜 ≥ G ∑ d_e² for legal depths d_e,
  with G = 3.7. Its proof is the Gram certificate in `CountExterior`.
* `mixed` is the cap between an inner and an omitted direction.
* `massNorm` turns exact mass into a lower bound for ∑ b². -/
noncomputable section
namespace D4
namespace Short
open Finset

/-! ### Depths -/

/-- The depth of an omitted site with inward fraction `x` when the inner
    excess is `s`: d(s, x) = (.2057 x - s²/8)₊. -/
def deep (s x : ℝ) := max 0 (0.2057*x - s^2/8)

lemma deepNonneg (s x : ℝ) : 0 ≤ deep s x := le_max_left _ _

lemma deepLow (s x : ℝ) : 0.2057*x - s^2/8 ≤ deep s x := le_max_right _ _

/-- A positive depth is a legal mixed cap: s(2 + σ, rad x) ≤ L/4 - d(σ, x)
    for 0 ≤ x ≤ 1 and 0 ≤ σ ≤ .005562. The proof uses the identity
    4r(2+σ)(L/4 - s(2+σ, r)) = (2r - Lσ)(L - r) - 2σ² and L - r = g x. -/
lemma deepCap {x s : ℝ} (xp : 0 ≤ x) (xt : x ≤ 1) (sp : 0 ≤ s) (su : s ≤ 0.005562)
    (hp : 0 < deep s x) : cap (2+s) (rad x) ≤ R/4 - deep s x := by
  have h : 0 < 0.2057*x - s^2/8 := by
    unfold deep at hp
    exact (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
  rw [deep, max_eq_right h.le]
  obtain ⟨r0,r1⟩ := radRange xp xt
  set r := rad x with hr
  have rp : 0 < r := by linarith
  have sp' : 0 < 2+s := by linarith
  have e : 4*r*(2+s)*(R/4-cap (2+s) r) = (2*r-R*s)*(R-r)-2*s^2 := by
    unfold cap
    field_simp
    linarith only [congrArg (fun y : ℝ => y*s) radSquare]
  have br : R - r = (R-2)*x := by rw [hr, rad]; ring
  have g0 := radLow
  have g1 := radHigh
  have A : 0 ≤ 2*(R-2) - 0.8228*(2+s) := by linarith
  have B : 2*(2*(R-2) - 0.8228*(2+s)) ≤ r*(2*(R-2) - 0.8228*(2+s)) :=
    mul_le_mul_of_nonneg_right r0 A
  have C1 : R*(R-2) ≤ 2.82843*0.82843 :=
    mul_le_mul g1.le (by linarith) (by linarith) (by norm_num)
  have C2 : R*s*(R-2) ≤ 2.82843*0.82843*0.005562 := by
    have := mul_le_mul C1 su sp (by norm_num)
    linarith only [this]
  have E : (2*r - R*s)*(R-2) - 0.8228*r*(2+s) =
      r*(2*(R-2) - 0.8228*(2+s)) - R*s*(R-2) := by ring
  have K1 : 0.8228*r*(2+s) ≤ (2*r - R*s)*(R-2) := by linarith only [E,B,C2,su,g0]
  have K2 : 0.8228*r*(2+s)*x ≤ (2*r - R*s)*(R-2)*x := mul_le_mul_of_nonneg_right K1 xp
  have K3 : 2*s^2 ≤ r*(2+s)*s^2/2 := by
    have : 4 ≤ r*(2+s) := by nlinarith
    nlinarith [sq_nonneg s]
  have M : 4*r*(2+s)*(0.2057*x - s^2/8) ≤ 4*r*(2+s)*(R/4-cap (2+s) r) := by
    rw [e, br]
    nlinarith only [K2, K3]
  have pos : 0 < 4*r*(2+s) := by positivity
  have := le_of_mul_le_mul_left M pos
  linarith only [this]

/-- The depth never exceeds the radial room: rad x ≤ L - 4d(σ, x). -/
lemma deepRad {x s : ℝ} (xp : 0 ≤ x) : rad x ≤ R - 4*deep s x := by
  unfold deep rad
  rcases le_total 0 (0.2057*x - s^2/8) with h|h
  · rw [max_eq_right h]
    nlinarith [radLow, sq_nonneg s]
  · rw [max_eq_left h]
    nlinarith [radLow]

/-- Young's inequality for the depth: d(σ, x)² ≥ (1 - ε)(.2057 x)² - σ⁴/(64ε),
    with ε = 1/1000. -/
lemma deepSq (s x : ℝ) (xp : 0 ≤ x) :
    (1-1/1000)*0.2057^2*x^2 - s^4*(1000/64) ≤ (deep s x)^2 := by
  have y : 0 ≤ 0.2057*x := by positivity
  have w : 0 ≤ (0.2057*x/1000 - s^2/8)^2 := sq_nonneg _
  rcases le_total 0 (0.2057*x - s^2/8) with h|h
  · rw [deep, max_eq_right h]
    nlinarith only [w, sq_nonneg (s^2)]
  · rw [deep, max_eq_left h]
    have z : (0.2057*x)^2 ≤ (s^2/8)^2 := by
      apply pow_le_pow_left₀ y
      linarith only [h]
    nlinarith only [z, sq_nonneg (s^2), sq_nonneg x]

/-! ### The exterior inequality and the mixed cap -/

variable {ι : Type*}

/-- Inequality (L) at a fixed set P of 24 inner directions. Let Q have at
    most 54 elements, with depths 0 ≤ d_e ≤ 11/200. Suppose that
    t_ie ≤ L/4 - d_e for i ∈ P whenever d_e > 0, and that
    t_ef ≤ s(L - 4d_e, L - 4d_f) for distinct e, f ∈ Q. Then
    3.7 ∑ d_e² ≤ 𝓜. A zero depth imposes no mixed condition. -/
def Exterior (P Q : Finset ι) (t : ι → ι → ℝ) : Prop :=
  Q.card ≤ 54 → ∀ d : ι → ℝ,
    (∀ j ∈ Q, 0 ≤ d j ∧ d j ≤ 11/200) →
    (∀ j ∈ Q, 0 < d j → ∀ i ∈ P, t i j ≤ R/4 - d j) →
    (∀ j ∈ Q, ∀ k ∈ Q, j ≠ k → t j k ≤ cap (R - 4*d j) (R - 4*d k)) →
    3.7 * norm2 Q d ≤ harm P t kernel

variable [DecidableEq ι] {S P Q : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}

/-- The mixed cap: t_ie ≤ s(2 + σ, rad b_e) for i ∈ P and e ∈ Q, since every
    inner radius is at most 2 + σ. -/
theorem mixed (h : Split S P Q t b) (i : ι) (hi : i ∈ P) (j : ι) (hj : j ∈ Q) :
    t i j ≤ cap (2+sigma P b) (rad (b j)) := by
  have ne : i ≠ j := by intro e; subst i; exact disjoint_left.mp h.dis hi hj
  have x := h.inner i hi
  have y := h.outer j hj
  have r := h.radBounds j y
  exact (h.sep i x j y ne).trans
    (capLeft (h.radBounds i x).1 (h.oneRadius i hi) r.1 r.2)

/-! ### Exact mass and the squared norm -/

/-- Let v ≥ 0 on Q with ∑ v³ ≥ 1 and every v_e ≤ X ≤ 1. Suppose that
    N a ≤ 1 and (N - x²)³ ≤ (1 - x³)² for a ≤ x ≤ X. Then ∑ v² ≥ N.
    Proof: let x be the largest v_e. If x ≤ a, then ∑ v² ≥ ∑ v³/x ≥ 1/a ≥ N.
    Otherwise the other sites carry ∑ v³ ≥ 1 - x³, so their ∑ v² has cube
    at least (1 - x³)² ≥ (N - x²)³. -/
theorem massNorm {v : ι → ℝ} (vp : ∀ j ∈ Q, 0 ≤ v j) (m : 1 ≤ mass Q v)
    {N a X : ℝ} (N0 : 0 ≤ N) (aN : N*a ≤ 1) (X1 : X ≤ 1)
    (vX : ∀ j ∈ Q, v j ≤ X)
    (poly : ∀ x, a ≤ x → x ≤ X → (N - x^2)^3 ≤ (1 - x^3)^2) : N ≤ norm2 Q v := by
  have ne : Q.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    subst e
    simp [mass] at m
    linarith
  obtain ⟨j, hj, mx⟩ := Q.exists_max_image v ne
  have n0 := normNonneg Q v
  rcases le_or_gt (v j) a with l|l
  · have k : mass Q v ≤ a * norm2 Q v := by
      unfold mass norm2
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have := mul_le_mul_of_nonneg_right ((mx i hi).trans l) (sq_nonneg (v i))
      linarith [show (v i)^3 = v i * (v i)^2 by ring]
    nlinarith [mul_nonneg N0 (show 0 ≤ a * norm2 Q v - 1 by linarith),
      mul_nonneg n0 (show 0 ≤ 1 - N*a by linarith)]
  · have x0 := vp j hj
    have x1 : v j ≤ 1 := (vX j hj).trans X1
    have me : mass (Q.erase j) v = mass Q v - (v j)^3 := by
      unfold mass
      rw [← sum_erase_add Q _ hj]
      ring
    have nn : norm2 Q v = (v j)^2 + norm2 (Q.erase j) v := by
      unfold norm2
      rw [← add_sum_erase Q _ hj]
    have r0 : 0 ≤ 1 - (v j)^3 := by linarith [pow_le_one₀ (n := 3) x0 x1]
    have r1 : 1 - (v j)^3 ≤ mass (Q.erase j) v := by linarith
    have sq := massSquare (Q.erase j) v (fun i hi => vp i (mem_of_mem_erase hi))
    have z3 : (1 - (v j)^3)^2 ≤ (norm2 (Q.erase j) v)^3 :=
      (pow_le_pow_left₀ r0 r1 2).trans sq
    have p := poly (v j) l.le (vX j hj)
    rw [nn]
    by_contra! c
    have z := pow_lt_pow_left₀ (show norm2 (Q.erase j) v < N - (v j)^2 by linarith)
      (normNonneg _ _) (by norm_num : (3:ℕ) ≠ 0)
    linarith

#print axioms deepCap
#print axioms deepSq
#print axioms mixed
#print axioms massNorm
end Short
end D4
