import RootWalk
import Mathlib.Tactic.FinCases

/-!
# Two coordinate descriptions of the contact lattice

The ordinary scaled D4 lattice uses integer vectors of even coordinate
sum multiplied by √2. A pair of orthogonal two-by-two Hadamard transforms
takes this to the lattice of integers of common parity.
Paper: propagation, `window:propagation`.
-/

noncomputable section
namespace D4.Rigidity

/-- The set √2 D4 at the unit-ball scale. -/
def scaledD4 : Set E :=
  {x | ∃ z : Fin 4 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * (z i : ℝ)}

def transform (x : E) : E :=
  WithLp.toLp 2 ![Real.sqrt 2 * (x 0 + x 1) / 2, Real.sqrt 2 * (x 0 - x 1) / 2,
                 Real.sqrt 2 * (x 2 + x 3) / 2, Real.sqrt 2 * (x 2 - x 3) / 2]

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma transform_involutive (x : E) : transform (transform x) = x := by
  have plus (a b : ℝ) :
      Real.sqrt 2 * ((Real.sqrt 2 * (a+b) / 2) + (Real.sqrt 2 * (a-b) / 2)) / 2 = a := by
    ring_nf
    rw [sqrt2_sq]
    ring
  have minus (a b : ℝ) :
      Real.sqrt 2 * ((Real.sqrt 2 * (a+b) / 2) - (Real.sqrt 2 * (a-b) / 2)) / 2 = b := by
    ring_nf
    rw [sqrt2_sq]
    ring
  ext i
  fin_cases i
  · exact plus (x 0) (x 1)
  · exact minus (x 0) (x 1)
  · exact plus (x 2) (x 3)
  · exact minus (x 2) (x 3)

lemma transform_norm (x : E) : ‖transform x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_four,transform,PiLp.toLp_apply,div_pow,mul_pow]
  ring

/-- A self-inverse real linear isometry. -/
def pair : Frame where
  toFun := transform
  invFun := transform
  left_inv := transform_involutive
  right_inv := transform_involutive
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> norm_num [transform,PiLp.toLp_apply] <;> ring
  map_smul' := by
    intro r x
    ext i
    fin_cases i <;> norm_num [transform,PiLp.toLp_apply] <;> ring
  norm_map' := transform_norm

@[simp] lemma pair_pair (x : E) : pair (pair x) = x := transform_involutive x

lemma common_scaled {x : E} (h : common x) : pair x ∈ scaledD4 := by
  obtain ⟨k,b,hk⟩ := h
  refine ⟨![k 0 + k 1 + b, k 0 - k 1, k 2 + k 3 + b, k 2 - k 3], ?_, ?_⟩
  · refine ⟨k 0 + k 2 + b, ?_⟩
    simp [Fin.sum_univ_four]
    ring
  · intro i
    change transform x i = _
    fin_cases i <;> norm_num [transform,PiLp.toLp_apply,hk] <;> ring

lemma scaled_common {x : E} (h : x ∈ scaledD4) : common (pair x) := by
  obtain ⟨z,⟨b,hb⟩,hz⟩ := h
  rw [Fin.sum_univ_four] at hb
  have hh : (z 0 : ℝ) + z 1 + z 2 + z 3 = (b:ℝ) + b := by exact_mod_cast hb
  refine ⟨![0, -z 1, b-(z 0 + z 1), b-(z 0 + z 1)-z 3], z 0 + z 1, ?_⟩
  intro i
  change transform x i = _
  fin_cases i <;> norm_num [transform,PiLp.toLp_apply,hz] <;>
    ring_nf <;> rw [sqrt2_sq] <;> linarith only [hh]

lemma pair_mem_iff (x : E) : pair x ∈ scaledD4 ↔ common x :=
  ⟨fun h => by simpa using scaled_common h, common_scaled⟩

lemma common_pair_iff (x : E) : common (pair x) ↔ x ∈ scaledD4 :=
  ⟨fun h => by simpa using common_scaled h, scaled_common⟩

theorem scaled_shells {P : Set E} (h : shells P scaledD4) :
    shells P {x | common x} := by
  intro p hp
  obtain ⟨F,hF⟩ := h p hp
  refine ⟨pair.trans F, ?_⟩
  intro v hv
  exact (hF (pair v) (by rw [LinearIsometryEquiv.norm_map, hv])).trans (pair_mem_iff v)

#print axioms D4.Rigidity.pair
#print axioms D4.Rigidity.pair_mem_iff
#print axioms D4.Rigidity.scaled_shells
end D4.Rigidity
