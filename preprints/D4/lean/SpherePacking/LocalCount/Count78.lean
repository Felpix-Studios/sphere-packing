import CountInterval
import CountExpansion
import CountBase

/-! At most 78 sites. The polynomial f = Σ A_j zonal_j has
    A = [80, 304, 615, 921, 1115, 1122, 935, 628, 315, 95, 0, 0, 34, 56, 48, 26, 7],
    f ≤ 0 on [-1, 3/4] and f(1)/A_0 = 6301/80 < 79. -/
noncomputable section
namespace D4
namespace Short
open SignCheck Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def capInt : List ℤ := [5757, -15470, -225304, 634270, 6622352, -2475200, -74574720, -58167200, 339566080, 506920960, -512196608, -1247500800, 47968256, 1188096000, 377208832, -411873280, -208732160]

theorem capInt_ok0 :
    nonnegative (changeVar (-256) (-178) 256 capInt) = true := by
  decide +kernel

theorem capInt_ok1 :
    nonnegative (changeVar (-178) (11) 256 capInt) = true := by
  decide +kernel

theorem capInt_ok2 :
    nonnegative (changeVar (11) (112) 256 capInt) = true := by
  decide +kernel

theorem capInt_ok3 :
    nonnegative (changeVar (112) (192) 256 capInt) = true := by
  decide +kernel

theorem capInt_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 3/4) :
    0 ≤ evalP capInt x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [capInt, evalP]
  clear hi
  by_cases h0 : 256 * x < (-178:ℝ)
  · apply leaf capInt (-256) (-178) 256 capInt_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 256 * x < (11:ℝ)
  · apply leaf capInt (-178) (11) 256 capInt_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 256 * x < (112:ℝ)
  · apply leaf capInt (11) (112) 256 capInt_ok2 <;> norm_num <;> linarith only [h1, h2]
  apply leaf capInt (112) (192) 256 capInt_ok3 <;> norm_num <;> linarith only [h2, h]

#print axioms capInt_sign

def countPoly (x : ℝ) : ℝ :=
  80 +
  304 * zonal 1 x +
  615 * zonal 2 x +
  921 * zonal 3 x +
  1115 * zonal 4 x +
  1122 * zonal 5 x +
  935 * zonal 6 x +
  628 * zonal 7 x +
  315 * zonal 8 x +
  95 * zonal 9 x +
  34 * zonal 12 x +
  56 * zonal 13 x +
  48 * zonal 14 x +
  26 * zonal 15 x +
  7 * zonal 16 x

theorem countPower (x : ℝ) : evalP capInt x = -7735 * countPoly x := by
  simp only [capInt, evalP, countPoly, zonal, U_one, U2, U3, U4, U5, U6, U7, U8, U9, U12, U13, U14, U15, U16]
  push_cast
  ring

theorem countSign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 3/4) : countPoly x ≤ 0 := by
  linarith only [capInt_sign lo hi, countPower x]

theorem countDiag : countPoly 1 = 6301 := by
  norm_num [countPoly, zonal_diag]

variable {ι : Type*} {S : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}

theorem countLow (pos : Positive S t) :
    80 * (S.card:ℝ)^2 ≤ harm S t countPoly := by
  have calcEq : harm S t countPoly =
      80 * (S.card:ℝ)^2 +
      304 * harm S t (zonal 1) +
      615 * harm S t (zonal 2) +
      921 * harm S t (zonal 3) +
      1115 * harm S t (zonal 4) +
      1122 * harm S t (zonal 5) +
      935 * harm S t (zonal 6) +
      628 * harm S t (zonal 7) +
      315 * harm S t (zonal 8) +
      95 * harm S t (zonal 9) +
      34 * harm S t (zonal 12) +
      56 * harm S t (zonal 13) +
      48 * harm S t (zonal 14) +
      26 * harm S t (zonal 15) +
      7 * harm S t (zonal 16) := by
    simp only [harm,countPoly,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
    ring
  rw [calcEq]
  linarith only [pos.simple 1, pos.simple 2, pos.simple 3, pos.simple 4, pos.simple 5, pos.simple 6, pos.simple 7, pos.simple 8, pos.simple 9, pos.simple 12, pos.simple 13, pos.simple 14, pos.simple 15, pos.simple 16]

theorem countHigh (f : Feasible S t b) (diag : ∀ i ∈ S, t i i = 1)
    (lo : ∀ i ∈ S, ∀ j ∈ S, -1 ≤ t i j) :
    harm S t countPoly ≤ S.card * (6301:ℝ) := by
  classical
  have const : S.card * (6301:ℝ) = ∑ _i ∈ S, countPoly 1 := by
    rw [sum_const,nsmul_eq_mul,countDiag]
  rw [const]
  apply sum_le_sum
  intro i hi
  rw [← sum_erase_add S _ hi, diag i hi]
  apply add_le_of_nonpos_left
  apply sum_nonpos
  intro j hj
  obtain ⟨ne,m⟩ := mem_erase.mp hj
  exact countSign (lo i hi j m) (globalCap f i hi j m (Ne.symm ne))

theorem count78 (f : Feasible S t b) (diag : ∀ i ∈ S, t i i = 1)
    (lo : ∀ i ∈ S, ∀ j ∈ S, -1 ≤ t i j) (pos : Positive S t) :
    S.card ≤ 78 := by
  by_contra! tooMany
  have l : (79:ℝ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt tooMany
  have u := (countLow pos).trans (countHigh f diag lo)
  nlinarith only [l,u]

#print axioms countPower
#print axioms countSign
#print axioms countDiag
#print axioms countLow
#print axioms countHigh
#print axioms count78
end Short
end D4
