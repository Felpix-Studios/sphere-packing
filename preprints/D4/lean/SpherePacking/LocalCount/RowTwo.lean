import Angular

/-! Row II alone gives D < .02, then σ ≤ .27803 D < .0055606. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*}

lemma compareCube (d n q m : ℝ) (u : 0 ≤ n) (v : 0 < q)
    (a : d^2 ≤ q^2*n^3) (z : q^2*m^3 ≤ d^2) : m ≤ n := by
  by_contra! h
  exact (not_lt_of_ge (z.trans a)) (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ h u (by decide : (3:ℕ) ≠ 0)) (pow_pos v 2))

lemma lineII (d n : ℝ) (lo : 0.08 ≤ d) (hi : d ≤ 0.16)
    (u : 0 ≤ n) (a : d^2 ≤ 0.20^2*n^3) :
    3.95*d+0.225 ≤ n := by
  apply compareCube _ _ _ _ u (by norm_num) a
  have l : 0 ≤ d-0.08 := by linarith
  have r : 0 ≤ 0.16-d := by linarith
  have e : 0.08^3*(d^2-0.20^2*(3.95*d+0.225)^3) =
      0.00006638316*(0.16-d)^3 +
      0.00190068596*(0.16-d)^2*(d-0.08) +
      0.00351957092*(0.16-d)*(d-0.08)^2 +
      0.00042308828*(d-0.08)^3 := by ring
  have h : 0 ≤ 0.08^3*(d^2-0.20^2*(3.95*d+0.225)^3) := by rw [e]; positivity
  linarith only [h]

/-- If D² ≤ .2² n³ on [.02, .08], then n ≥ 5.45 D + .1063 (Bernstein
    coefficients of the cubic are nonnegative). -/
lemma lineIIb (d n : ℝ) (lo : 0.02 ≤ d) (hi : d ≤ 0.08)
    (u : 0 ≤ n) (a : d^2 ≤ 0.20^2*n^3) :
    5.45*d+0.1063 ≤ n := by
  apply compareCube _ _ _ _ u (by norm_num) a
  have l : 0 ≤ d-0.02 := by linarith
  have r : 0 ≤ 0.08-d := by linarith
  have e : 0.06^3*(d^2-0.20^2*(5.45*d+0.1063)^3) =
      0.00000079857692*(0.08-d)^3 +
      0.00058346123916*(0.08-d)^2*(d-0.02) +
      0.00200190910356*(0.08-d)*(d-0.02)^2 +
      0.00002061512132*(d-0.02)^3 := by ring
  have h : 0 ≤ 0.06^3*(d^2-0.20^2*(5.45*d+0.1063)^3) := by rw [e]; positivity
  linarith only [h]

namespace Split
variable [DecidableEq ι] {S P Q : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}
variable (h : Split S P Q t b)
include h

/-- For .02 ≤ D < .16 the marked row II inequality gives
    .13559 − .155143(1 − n) < E ≤ 9σ/4 with D² ≤ .2² n³. With σ ≤ .285 D on
    [.02, .08] (`lineIIb`) and σ ≤ .294 D on [.08, .16] (`lineII`) this is
    impossible. -/
theorem shortII (sym : ∀ i ∈ P, ∀ j ∈ P, t i j = t j i)
    (proj : Transverse P t) (dispersion : spread S b < 0.255)
    (rowII : Row P Q t 0.514846 0.70741 0.59407 0.13559 (-0.155143)) :
    loss P b < 0.02 ∧ sigma P b ≤ 0.27803 * loss P b ∧ sigma P b < 0.0055606 := by
  have u := h.low dispersion
  have cost := h.second u.le
  have top := h.angularUpper sym proj (h.ppCap (by unfold maxCap; linarith))
  have small : loss P b < 0.02 := by
    by_contra! high
    obtain ⟨n,nn,nc,p⟩ := h.marked (k:=0.58) (q:=0.20) (U:=2.048) rowII
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by norm_num) (by linarith only [radLow]) (by norm_num [cap]) (by norm_num [cap])
    rcases le_total (loss P b) 0.08 with l|l
    · have w := h.first l
      have g := lineIIb _ _ high l nn nc
      linarith only [g,w,top,p,high,l]
    · have g := lineII _ _ l u.le nn nc
      linarith only [g,cost,top,p,l,u]
  have c := h.cost (m := 0.9932) (k := 0.27803) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num)
  exact ⟨small, c, by linarith⟩

end Split
#print axioms compareCube
#print axioms lineII
#print axioms lineIIb
#print axioms Split.shortII
end D4
