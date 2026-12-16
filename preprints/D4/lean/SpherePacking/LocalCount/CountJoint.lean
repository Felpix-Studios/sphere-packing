import CountGram
import PreferredCount
import CountExpansion

/-! The seven blocks of the exterior Gram certificate for inequality (L):
    degree 7, depth limit Δ = 11/200 (`D` here). Blocks 1 to 5 couple the harmonic
    observable to the omitted depths; blocks 6 and 7 are plain 2 × 2 blocks.
    The diagonal of the omitted-omitted kernel is at most 3.71956. -/
noncomputable section
namespace D4
namespace Short
namespace Joint
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def D : ℝ := 11/200
def τ : ℝ := (681624560443/1099511627776)

theorem τpos : 0 < τ := by norm_num [τ]
theorem Dpos : 0 < D := by norm_num [D]

theorem radLeft : 2.828427124746190 < R := by
  unfold R
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)

theorem radRight : R < 2.828427124746191 := by
  unfold R
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

variable {ι : Type*} {S : Finset ι} {t : ι → ι → ℝ}

def block1 : Bundle := Bundle.term 1 (7636774326155519/576460752303423488) (τ*1/16) (τ*D*(4*R)/16)
  (228632831863/1099511627776) (-639168317/68719476736) (122272249241/1099511627776)

theorem positive1 (p : Positive S t) : block1.Good S t := by
  unfold block1
  apply Bundle.good₃ p
  · norm_num
  · unfold τ
    linarith only [radSquare]
  · unfold τ D
    linarith only [radSquare,radLeft,radRight]

def block2 : Bundle := Bundle.term 2 (1332883534079027/36028797018963968) (τ*(3*R/4)/16) (τ*D*15/16)
  (121509091757/549755813888) (16112364583/549755813888) (40080732119/549755813888)

theorem positive2 (p : Positive S t) : block2.Good S t := by
  unfold block2
  apply Bundle.good₃ p
  · norm_num
  · unfold τ
    linarith only [radSquare]
  · unfold τ D
    linarith only [radSquare,radLeft,radRight]

def block3 : Bundle := Bundle.term 3 (4661735095876931/144115188075855872) (τ*4/16) (τ*D*(4*R)/16)
  (816456065381/1099511627776) (15876344325/137438953472) (9879123825/549755813888)

theorem positive3 (p : Positive S t) : block3.Good S t := by
  unfold block3
  apply Bundle.good₃ p
  · norm_num
  · unfold τ
    linarith only [radSquare]
  · unfold τ D
    linarith only [radSquare,radLeft,radRight]

def block4 : Bundle := Bundle.term 4 (2449687917271515/72057594037927936) (τ*(5*R/4)/16) (τ*D*5/16)
  (43596913/67108864) (4445956939/274877906944) (2933646545/274877906944)

theorem positive4 (p : Positive S t) : block4.Good S t := by
  unfold block4
  apply Bundle.good₃ p
  · norm_num
  · unfold τ
    linarith only [radSquare]
  · unfold τ D
    linarith only [radSquare,radLeft,radRight]

def block5 : Bundle := Bundle.term 5 (8156984935013927/576460752303423488) (τ*3/16) (τ*D*0/16)
  (1049877356995/1099511627776) (-10693431/549755813888) (35695899/1099511627776)

theorem positive5 (p : Positive S t) : block5.Good S t := by
  unfold block5
  apply Bundle.good₃ p
  · norm_num
  · unfold τ
    linarith only [radSquare]
  · unfold τ D
    linarith only [radSquare,radLeft,radRight]

def block6 : Bundle := Bundle.term 6 0 0 0
  (264553867701/549755813888) (-35604035049/274877906944) (4791643055/137438953472)

theorem positive6 (p : Positive S t) : block6.Good S t := by
  unfold block6
  apply Bundle.good₂ p <;> norm_num

def block7 : Bundle := Bundle.term 7 0 0 0
  (254154147593/549755813888) (-99875566547/549755813888) (9812086975/137438953472)

theorem positive7 (p : Positive S t) : block7.Good S t := by
  unfold block7
  apply Bundle.good₂ p <;> norm_num

def B : Bundle :=
  Bundle.plus block1 (
  Bundle.plus block2 (
  Bundle.plus block3 (
  Bundle.plus block4 (
  Bundle.plus block5 (
  Bundle.plus block6 block7)))))

theorem positive (p : Positive S t) : B.Good S t :=
    (positive1 p).add (
    (positive2 p).add (
    (positive3 p).add (
    (positive4 p).add (
    (positive5 p).add (
    (positive6 p).add (positive7 p))))))

theorem Bμ (x : ℝ) : B.μ x = kernel x := by
  simp only [B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7, zero_mul, add_zero]
  simp only [kernel, zonal, U_one, U2, U3, U4, U5]
  push_cast
  ring

theorem Bl (x : ℝ) : B.l x = τ*((x-R/4)*x^2*(x+R/4)^2) := by
  simp only [B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7, zero_mul, add_zero]
  simp only [zonal, U_one, U2, U3, U4, U5]
  push_cast
  have cube : R^3 = 8*R := by rw [pow_succ,radSquare]
  ring_nf
  rw [cube,radSquare]
  ring

theorem Bm (x : ℝ) : B.m x = τ*D*(x^2*(x+R/4)^2-1/4) := by
  simp only [B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7, zero_mul, add_zero]
  simp only [zonal, U_one, U2, U3, U4, U5]
  push_cast
  ring_nf
  rw [radSquare]
  ring

theorem diagonal :
    B.p 1 ≤ 3.71956 ∧ B.p 1+2*B.r 1+B.s 1 ≤ 3.71956 ∧ 0 ≤ B.s 1 := by
  norm_num [B, Bundle.plus, Bundle.term, block1, block2, block3, block4, block5, block6, block7, zonal_diag]

#print axioms τpos
#print axioms Dpos
#print axioms radLeft
#print axioms radRight
#print axioms positive1
#print axioms positive2
#print axioms positive3
#print axioms positive4
#print axioms positive5
#print axioms positive6
#print axioms positive7
#print axioms positive
#print axioms Bμ
#print axioms Bl
#print axioms Bm
#print axioms diagonal
end Joint
end Short
end D4
