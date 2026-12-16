import CountBank
import CountFree
import CountBlocksII
import CountBlocksMass
import CountBlocksU

/-! The actual positive forms for the dispersion, marked and unmarked
    rows, with the spinor kernel left as a separate input. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {t : ι → ι → ℝ}

namespace MassData

def forms (t : ι → ι → ℝ) (b : ι → ℝ) (K : Finset ι → Finset ι → ℝ) : Forms.Grams ι where
  K := K
  H i j k := Block.full pivot₀ pivot₁ (b i ^ 3) (b j ^ 3) (b k ^ 3) (t i j) (t i k) (t j k)
  G i j := free (t i j) (b i) (b j)

theorem good {b : ι → ℝ} (phys : Physical.Realized S t) (f : Feasible S t b)
    {K : Finset ι → Finset ι → ℝ} (p : Zonal.PSD (S.powersetCard 2) K) :
    Forms.Good S (forms t b K) where
  pair := p
  pivot i hi := Block.fullPSD phys hi (erase_subset i S) pivot₀_valid pivot₁_valid
    (fun j => b j ^ 3) (pow_nonneg (f.pos i hi).le _) (pow_le_one₀ (f.pos i hi).le (f.top i hi))
  free := positive phys b

#print axioms good
end MassData

namespace EdgeU

def harmonic (x : ℝ) := weight15 * Short.zonal 15 x + weight16 * Short.zonal 16 x

def forms (t : ι → ι → ℝ) (K : Finset ι → Finset ι → ℝ) : Forms.Grams ι where
  K := K
  H i j k := Block.transverse Block.single pivot 0.503 0.503 false false (t i j) (t i k) (t j k)
  G i j := harmonic (t i j)

theorem good (phys : Physical.Realized S t)
    {K : Finset ι → Finset ι → ℝ} (p : Zonal.PSD (S.powersetCard 2) K) :
    Forms.Good S (forms t K) where
  pair := p
  pivot i hi := Block.transversePSD phys hi (erase_subset i S) pivot_valid
    (fun _ => 0.503) (fun _ => false)
  free := by
    have h (n : ℕ) : Zonal.PSD S (fun i j => Short.zonal n (t i j)) := by
      obtain ⟨v,e,rfl⟩ := phys
      have g := Physical.free_product e (Zonal.PSD.square S (fun _ => 1)) n
      simpa only [one_mul,mul_one] using g
    exact ((h 15).scale weight15_positive.le).add ((h 16).scale weight16_positive.le)

#print axioms good
end EdgeU

def EdgeII.bank : Block.Draw where
  c := 0.514846
  b₀ := 0.70741
  b₁ := 0.59407
  inner := EdgeII.inner
  outer₀ := EdgeII.outside₀
  outer₁ := EdgeII.outside₁
  free := EdgeII.freeGram
  innerGood := EdgeII.inner_valid
  outer₀Good := EdgeII.outside₀_valid
  outer₁Good := EdgeII.outside₁_valid
  freeGood := EdgeII.freeGram_valid
  order := by norm_num

#print axioms EdgeII.bank
end D4
