import CountBottom
import CountInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Return to exact mass: σ < .0001

This is the step of the local count after row II and the upper bound (U).
At that point D < .02, σ ≤ .27803 D, σ < .0055606 and 𝓜 ≤ 9σ/4 + .000407.
Suppose σ ≥ .0001 and put y³ = σ/.27803, so .0711 ≤ y ≤ .2715 and the
omitted mass is at least y³. Let x₁ be the largest inward fraction b_e of
an omitted site, and C = .2057 the depth slope of `deep`.

* Case A, x₁ ≥ .97 y. That site has depth at least h = .97 C y - .0055606²/8,
  and h lies in [.014, .0565]. A zonal test from the polynomial
  p_h(t) = (t - a₁ + h)(t² + (a₁ + 1.2 h)t + .59 h)², a₁ = .70711,
  gives 𝓜 ≥ 4.5 h² (`famGamma` and `single`).
* Case B, x₁ < .97 y. All depths are at most 11/200, so (L) applies, and
  `massNorm` gives ∑ b_e² ≥ 1.13 y². Hence
  𝓜 ≥ 3.7((1 - ε)C²·1.13 y² - 54σ₁⁴/(64ε)), with ε = 1/1000 and
  σ₁ = .0055606, the fixed upper bound for σ from row II.

In each case a cubic in y exceeds 9σ/4 + .000407 on [.0711, .2715].
The data are five integer polynomials: c₀(h) and F(h) for the family, the
cubics of cases A and B, and the norm polynomial (1 - x³)² - (1.13 - x²)³.
Each is nonnegative on its interval by one SignCheck leaf. -/
noncomputable section
namespace D4
namespace Short
open Finset SignCheck

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- One SignCheck leaf on the closed interval [a/d, b/d]. -/
theorem signOn (p : List ℤ) (a b d : ℤ) (ok : nonnegative (changeVar a b d p) = true)
    (hd : 0 < (d:ℝ)) (top : 0 ≤ evalP p ((b:ℝ)/d)) {x : ℝ}
    (lo : (a:ℝ)/d ≤ x) (hi : x ≤ (b:ℝ)/d) : 0 ≤ evalP p x := by
  rcases hi.eq_or_lt with e|e
  · rw [e]; exact top
  · apply leaf p a b d ok hd
    · have := (div_le_iff₀ hd).mp lo; linarith
    · have := (lt_div_iff₀ hd).mp e; linarith

/-! ### The test family of case A -/

def a₁ : ℝ := 0.70711

/-- The test polynomial p_h. It is ≤ 0 for t ≤ a₁ - h. -/
def fam (h t : ℝ) : ℝ := (t - a₁ + h)*(t^2 + (a₁ + 6/5*h)*t + 59/100*h)^2

/-- c₀(h), ..., c₅(h): the coefficients of p_h in the basis P_0 = 1, P_1, ..., P_5. -/
def fc0 (h : ℝ) : ℝ :=
  1/8*a₁ - 1/4*a₁^3 + (17/40 - 7/20*a₁^2)*h + (649/1000 - 1081/10000*a₁)*h^2 + 7081/10000*h^3
def fc1 (h : ℝ) : ℝ :=
  5/16 - 1/2*a₁^2 + (59/100 + a₁ - 59/50*a₁^2)*h + (22681/10000 - 59/250*a₁)*h^2 + 177/125*h^3
def fc2 (h : ℝ) : ℝ :=
  9/16*a₁ - 3/4*a₁^3 + (153/80 - 21/20*a₁^2)*h + (1947/1000 + 18/25*a₁)*h^2 + 27/25*h^3
def fc3 (h : ℝ) : ℝ :=
  1/2 - 1/2*a₁^2 + (59/100 + a₁)*h + 48/25*h^2
def fc4 (h : ℝ) : ℝ :=
  5/16*a₁ + 17/16*h
def fc5 (_h : ℝ) : ℝ :=
  3/16

theorem famZonal (h t : ℝ) :
    fam h t = fc0 h + test5 (fc1 h) (fc2 h) (fc3 h) (fc4 h) (fc5 h) t := by
  unfold fam test5 fc0 fc1 fc2 fc3 fc4 fc5
  simp only [zonal, U_one, U2, U3, U4, U5]
  push_cast
  ring

/-- If c₀(h) > 0, then (p_h - c₀(h))/c₀(h) ≤ -1 for t ≤ a₁ - h. -/
theorem famTest {h : ℝ} (hc : 0 < fc0 h) (x : ℝ) (hx : x ≤ a₁ - h) :
    test5 (fc1 h/fc0 h) (fc2 h/fc0 h) (fc3 h/fc0 h) (fc4 h/fc0 h) (fc5 h/fc0 h) x ≤ -1 := by
  have s : test5 (fc1 h/fc0 h) (fc2 h/fc0 h) (fc3 h/fc0 h) (fc4 h/fc0 h) (fc5 h/fc0 h) x =
      test5 (fc1 h) (fc2 h) (fc3 h) (fc4 h) (fc5 h) x / fc0 h := by
    unfold test5
    ring
  have n : fam h x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rw [s, div_le_iff₀ hc]
  linarith [famZonal h x]

/-! ### Five sign facts -/

def famC : List ℤ := [-7218835431, 999993627060000, 2290245636000000, 2832400000000000, 0]

/-- c₀(h) > 0 on the range of h. -/
theorem famC_sign {v : ℝ} (lo : (7/500:ℝ) ≤ v) (hi : v ≤ (113/2000:ℝ)) :
    0 ≤ fc0 v - (1/1000000:ℝ) := by
  have e : evalP famC v = (4000000000000000:ℝ) * (fc0 v - (1/1000000:ℝ)) := by
    simp only [famC, evalP, fc0, a₁]
    push_cast
    ring
  have s := signOn (x := v) famC 28 113 2000 (by decide +kernel) (by norm_num)
    (by norm_num [famC, evalP]) (by push_cast; linarith) (by push_cast; linarith)
  rw [e] at s
  linarith

def famF : List ℤ := [1964797121163332536122182913235217814795139333995629009764445859713235127217229846739869882711423, -1220804630585767396117450130510162600199189067184318449028843420535616644486077299530688806019329960000, 32637924576035736014110063071806440382033759248337255455563126935733608132345918457433121158035418306517504, -327948384112690468596615331001557174385414130419473350878489521738344331211377833647884709263945045422080000, -3670115053359130138839967840178710960604197342518625352544081867436999789718890594578405905613995312128000000, -11374228699413767235269116376425576502776716128660654931225784771677524190215219946777767372778577920000000000, -18449022547828244581616830993154178329970521055314907619986042873263372328209811072675468385075200000000000000, -14046995477577908666025297629636146615279478463263104798771028165263432903845645825878261760000000000000000000, -4335072209385386208052152398761562711622211027647235680656009502626775838395362967552000000000000000000000000, 0]

/-- F(h) = 576 c₀(h)² - 9/2 h² ∑ c_k(h)²/μ_k ≥ 0 on the range of h. -/
theorem famF_sign {v : ℝ} (lo : (7/500:ℝ) ≤ v) (hi : v ≤ (113/2000:ℝ)) :
    0 ≤ 576*fc0 v^2 - 9/2*v^2*weight5 (fc1 v) (fc2 v) (fc3 v) (fc4 v) (fc5 v) := by
  have e : evalP famF v = (15802977465501408870945732960517627590561489156397229557497206901837272135145250000000000000000000000000000/3:ℝ) * (576*fc0 v^2 - 9/2*v^2*weight5 (fc1 v) (fc2 v) (fc3 v) (fc4 v) (fc5 v)) := by
    simp only [famF, evalP, fc0, fc1, fc2, fc3, fc4, fc5, a₁, weight5, μ₁, μ₂, μ₃, μ₄, μ₅]
    push_cast
    ring
  have s := signOn (x := v) famF 28 113 2000 (by decide +kernel) (by norm_num)
    (by norm_num [famF, evalP]) (by push_cast; linarith) (by push_cast; linarith)
  rw [e] at s
  linarith

def cubeA : List ℤ := [-10855998207381419718912557, -185084730711553200000000, 4777418620920000000000000000, -16681800000000000000000000000]

/-- Case A fails: the family bound exceeds the upper bound for 𝓜. -/
theorem cubeA_sign {v : ℝ} (lo : (711/10000:ℝ) ≤ v) (hi : v ≤ (543/2000:ℝ)) :
    0 ≤ 9/2*(0.2057*(97/100)*v - 0.0055606^2/8)^2 - (9*0.27803/4*v^3 + 0.000407) - (1/10000000:ℝ) := by
  have e : evalP cubeA v = (80000000000000000000000000000/3:ℝ) * (9/2*(0.2057*(97/100)*v - 0.0055606^2/8)^2 - (9*0.27803/4*v^3 + 0.000407) - (1/10000000:ℝ)) := by
    simp only [cubeA, evalP]
    push_cast
    ring
  have s := signOn (x := v) cubeA 711 2715 10000 (by decide +kernel) (by norm_num)
    (by norm_num [cubeA, evalP]) (by push_cast; linarith) (by push_cast; linarith)
  rw [e] at s
  linarith

def cubeB : List ℤ := [-27338980662411200706173, 0, 11782107477954000000000000, -41704500000000000000000000]

/-- Case B fails: inequality (L) exceeds the upper bound for 𝓜. -/
theorem cubeB_sign {v : ℝ} (lo : (711/10000:ℝ) ≤ v) (hi : v ≤ (543/2000:ℝ)) :
    0 ≤ (37/10:ℝ)*((1-1/1000)*0.2057^2*(113/100)*v^2 - 54*(0.0055606^4*(1000/64))) - (9*0.27803/4*v^3 + 0.000407) - (1/10000000:ℝ) := by
  have e : evalP cubeB v = (200000000000000000000000000/3:ℝ) * ((37/10:ℝ)*((1-1/1000)*0.2057^2*(113/100)*v^2 - 54*(0.0055606^4*(1000/64))) - (9*0.27803/4*v^3 + 0.000407) - (1/10000000:ℝ)) := by
    simp only [cubeB, evalP]
    push_cast
    ring
  have s := signOn (x := v) cubeB 711 2715 10000 (by decide +kernel) (by norm_num)
    (by norm_num [cubeB, evalP]) (by push_cast; linarith) (by push_cast; linarith)
  rw [e] at s
  linarith

def normG : List ℤ := [-442897, 0, 3830700, -2000000, -3390000, 0, 2000000]

/-- The polynomial input of `massNorm`: (1 - x³)² ≥ (113/100 - x²)³. -/
theorem normG_sign {v : ℝ} (lo : (22/25:ℝ) ≤ v) (hi : v ≤ (97/100:ℝ)) :
    0 ≤ (1 - v^3)^2 - (113/100 - v^2)^3 := by
  have e : evalP normG v = (1000000:ℝ) * ((1 - v^3)^2 - (113/100 - v^2)^3) := by
    simp only [normG, evalP]
    push_cast
    ring
  have s := signOn (x := v) normG 88 97 100 (by decide +kernel) (by norm_num)
    (by norm_num [normG, evalP]) (by push_cast; linarith) (by push_cast; linarith)
  rw [e] at s
  linarith

/-- The family bound: for h in [.014, .0565], c₀(h) > 0 and the price W of the
    test satisfies 4.5 h² W ≤ 576. With `single` this gives 𝓜 ≥ 4.5 h². -/
theorem famGamma {h : ℝ} (h0 : (7/500:ℝ) ≤ h) (h1 : h ≤ (113/2000:ℝ)) :
    0 < fc0 h ∧ 9/2*h^2*weight5 (fc1 h/fc0 h) (fc2 h/fc0 h) (fc3 h/fc0 h)
      (fc4 h/fc0 h) (fc5 h/fc0 h) ≤ 576 := by
  have c := famC_sign h0 h1
  have f := famF_sign h0 h1
  have cp : 0 < fc0 h := by linarith
  refine ⟨cp, ?_⟩
  have w : weight5 (fc1 h/fc0 h) (fc2 h/fc0 h) (fc3 h/fc0 h) (fc4 h/fc0 h) (fc5 h/fc0 h) =
      weight5 (fc1 h) (fc2 h) (fc3 h) (fc4 h) (fc5 h) / fc0 h^2 := by
    unfold weight5
    field_simp
  rw [w, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-! ### The two cases -/

variable {ι : Type*} [DecidableEq ι] {S P Q : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}

/-- Return to exact mass. Under the conclusions of row II and (U), that is
    𝓜 ≤ 9σ/4 + .000407, σ ≤ .27803 D and σ < .0055606, the inequality (L) and
    the single-site bound force σ < .0001. -/
theorem bottom (h : Split S P Q t b) (ext : Exterior P Q t) (one : ∀ e ∈ Q, Single P t e)
    (up : harm P t kernel ≤ 9*sigma P b/4 + 0.000407)
    (cost : sigma P b ≤ 0.27803 * loss P b) (sc : sigma P b < 0.0055606) :
    sigma P b < 0.0001 := by
  by_contra! s0
  have sp : 0 ≤ sigma P b := h.sigmaPos
  have bp : ∀ j ∈ Q, 0 ≤ b j := fun j hj => (h.pos j (h.outer j hj)).le
  have bt : ∀ j ∈ Q, b j ≤ 1 := fun j hj => h.top j (h.outer j hj)
  have st : sigma P b ≤ 0.005562 := by linarith
  -- the scale y with y³ = σ/.27803
  set y := (sigma P b/0.27803) ^ ((3:ℕ)⁻¹ : ℝ) with hydef
  have hy : y^3 = sigma P b/0.27803 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have yp : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have y0 : (711/10000:ℝ) ≤ y := by
    by_contra! c
    have := pow_lt_pow_left₀ c yp.le (by norm_num : (3:ℕ) ≠ 0)
    rw [hy] at this
    have : sigma P b < 0.0001 := by
      rw [div_lt_iff₀ (by norm_num)] at this; norm_num at this; linarith
    linarith
  have y1 : y ≤ (543/2000:ℝ) := by
    by_contra! c
    have := pow_lt_pow_left₀ c (by norm_num) (by norm_num : (3:ℕ) ≠ 0)
    rw [hy, lt_div_iff₀ (by norm_num)] at this
    norm_num at this
    linarith
  have upy : harm P t kernel ≤ 9*0.27803/4*y^3 + 0.000407 := by
    have e : 9*0.27803/4*(sigma P b/0.27803) = 9*sigma P b/4 := by ring
    rw [hy, e]; linarith
  -- the omitted mass is at least y³
  have mass1 : y^3 ≤ mass Q b := by
    rw [hy, h.balance, div_le_iff₀ (by norm_num)]; linarith
  have ne : Q.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    subst e
    simp [mass] at mass1
    have := pow_pos yp 3
    linarith
  obtain ⟨j₁, hj, mx⟩ := Q.exists_max_image b ne
  have s2 : (sigma P b)^2 ≤ 0.0055606^2 := pow_le_pow_left₀ sp sc.le 2
  by_cases big : 97/100*y ≤ b j₁
  · -- case A: the site j₁ has depth at least hh
    set hh := 0.2057*(97/100)*y - 0.0055606^2/8 with hhdef
    have dj : hh ≤ deep (sigma P b) (b j₁) := by
      have := deepLow (sigma P b) (b j₁)
      rw [hhdef]; nlinarith
    have hh0 : (7/500:ℝ) ≤ hh := by rw [hhdef]; norm_num; linarith
    have hh1 : hh ≤ (113/2000:ℝ) := by rw [hhdef]; norm_num; linarith
    obtain ⟨cp, gam⟩ := famGamma hh0 hh1
    have pos : 0 < deep (sigma P b) (b j₁) := by linarith
    have cap := deepCap (bp j₁ hj) (bt j₁ hj) sp st pos
    have Rq : R/4 < a₁ := by unfold a₁; linarith [radHigh]
    have caps : ∀ i ∈ P, t i j₁ ≤ a₁ - hh := fun i hi => by
      have := mixed h i hi j₁ hj
      linarith
    have k := one j₁ hj _ _ _ _ _ _ (fun x _ hx => famTest cp x hx) caps
    set W := weight5 (fc1 hh/fc0 hh) (fc2 hh/fc0 hh) (fc3 hh/fc0 hh) (fc4 hh/fc0 hh) (fc5 hh/fc0 hh)
    have W0 : 0 ≤ W := weightNonneg _ _ _ _ _
    have Wp : 0 < W := by
      rcases W0.eq_or_lt with z|z
      · rw [← z] at k; norm_num at k
      · exact z
    have lowM : 9/2*hh^2 ≤ harm P t kernel := by
      by_contra! c
      have := mul_lt_mul_of_pos_left c Wp
      nlinarith
    have q := cubeA_sign y0 y1
    rw [hhdef] at lowM
    linarith
  · -- case B: every depth is at most 11/200, and (L) applies
    push Not at big
    have small : ∀ j ∈ Q, b j < 97/100*y := fun j hj => (mx j hj).trans_lt big
    have range : ∀ j ∈ Q, 0 ≤ deep (sigma P b) (b j) ∧ deep (sigma P b) (b j) ≤ 11/200 := by
      intro j hj
      refine ⟨deepNonneg _ _, ?_⟩
      have := small j hj
      unfold deep
      apply max_le (by norm_num)
      nlinarith [sq_nonneg (sigma P b)]
    have ok : ∀ j ∈ Q, 0 < deep (sigma P b) (b j) → ∀ i ∈ P,
        t i j ≤ R/4 - deep (sigma P b) (b j) :=
      fun j hj pos i hi => (mixed h i hi j hj).trans (deepCap (bp j hj) (bt j hj) sp st pos)
    have qq : ∀ j ∈ Q, ∀ k ∈ Q, j ≠ k →
        t j k ≤ cap (R - 4*deep (sigma P b) (b j)) (R - 4*deep (sigma P b) (b k)) := by
      intro j hj k hk ne
      have x := h.radBounds j (h.outer j hj)
      have z := h.radBounds k (h.outer k hk)
      exact (h.sep j (h.outer j hj) k (h.outer k hk) ne).trans
        (capBoth x.1 z.1 (deepRad (bp j hj)) (deepRad (bp k hk)) z.2
          (by linarith [deepNonneg (sigma P b) (b j)]))
    have lo := ext h.rest (fun j => deep (sigma P b) (b j)) range ok qq
    have young : (1-1/1000)*0.2057^2*norm2 Q b - 54*(0.0055606^4*(1000/64)) ≤
        norm2 Q (fun j => deep (sigma P b) (b j)) := by
      have a := sum_le_sum (s:=Q) (fun j hj => deepSq (sigma P b) (b j) (bp j hj))
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at a
      have cnt : (Q.card : ℝ) ≤ 54 := by exact_mod_cast h.rest
      have s4 : (sigma P b)^4 ≤ 0.0055606^4 := pow_le_pow_left₀ sp sc.le 4
      have x := mul_le_mul cnt
        (show (sigma P b)^4*(1000/64) ≤ 0.0055606^4*(1000/64) by linarith)
        (by positivity) (by norm_num)
      unfold norm2
      linarith
    -- exact mass for the scaled fractions b_e/y gives ∑ b_e² ≥ 1.13 y²
    have m' : (1:ℝ) ≤ mass Q (fun j => b j / y) := by
      have e : mass Q (fun j => b j / y) = mass Q b / y^3 := by
        unfold mass; rw [div_eq_mul_inv, sum_mul]
        exact sum_congr rfl fun j _ => by rw [div_pow, div_eq_mul_inv]
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    have nb := massNorm (fun j hj => div_nonneg (bp j hj) yp.le) m'
      (N := (113/100:ℝ)) (a := (22/25:ℝ)) (X := (97/100:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (fun j hj => by rw [div_le_iff₀ yp]; linarith [small j hj])
      (fun x lo hi => by linarith [normG_sign lo hi])
    have e2 : norm2 Q (fun j => b j / y) = norm2 Q b / y^2 := by
      unfold norm2; rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun j _ => by rw [div_pow, div_eq_mul_inv]
    rw [e2, le_div_iff₀ (by positivity)] at nb
    have q := cubeB_sign y0 y1
    linarith

#print axioms famGamma
#print axioms bottom
end Short
end D4
