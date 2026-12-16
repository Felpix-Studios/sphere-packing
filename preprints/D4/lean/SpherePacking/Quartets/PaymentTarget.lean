import CountSeedDecode
import PaymentAtoms
import CreditChebProof

/-!
# Identify the independent target by exact integer arithmetic

The target may have a much smaller common denominator than the expression
obtained from the weights, the boundary terms and the kernel. Lift the
target, restore the missing factor and use uniqueness at the wider width
before invoking the signed Chebyshev bound at the narrower width.
-/
namespace D4.Seed
open Six Frac
variable {w W d k n N b D A B C : ℕ} {q z : ℤ} {V : ℝ}

theorem target_bound {x y r u v t : ℝ}
    (h : Rep W [x,y,r,u,v,t] d b z ((N:ℝ)*V))
    (hw : 0 < W) (hf : Fits W b) (hb : Fits W (C*2^k))
    (hk : k < w) (hc : Fits w (2^k * 4^d * 4^6)) (hn : 0 < N) (hb' : 0 < B)
    (hd : C*D=N) (clipOK : clip w k 6 d q = q)
    (equal : z = (C:ℤ) * Unsigned.widen w W (2^k) 6 d q)
    (charge : Spectral.uniformCharge w d (2^k) q * B ≤ 2^d * D * A)
    (unit : ∀ X ∈ [x,y,r,u,v,t], |X| ≤ 1) :
    V ≤ (A:ℝ)/B := by
  have fit : Fits w (2^k) := by
    unfold Fits at *
    have pos : 0 < 4^d * 4^6 := by positivity
    rw [mul_assoc (2^k)] at hc
    have l := Nat.mul_le_mul_left (2^k) pos
    omega
  have a := decode_rep x y r u v t hk d q
  rw [clipOK] at a
  have eq := h.unique (((Unsigned.widen_rep a fit W).mulNat C).eq_word equal.symm) hw hf hb
  have hcharge := Spectral.uniform a (unit _ (by simp)) (unit _ (by simp))
    (unit _ (by simp)) (unit _ (by simp)) (unit _ (by simp)) (unit _ (by simp)) (by omega) hc
  have npos : 0 < (N:ℝ) := by positivity
  have bd : (Spectral.uniformCharge w d (2^k) q:ℝ) * B ≤ (2:ℝ)^d * D * A := by
    exact_mod_cast charge
  have bound := (mul_le_mul_of_nonneg_right hcharge (by positivity : (0:ℝ) ≤ B)).trans bd
  have upper := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_abs_self _) (show 0 ≤ (2:ℝ)^d by positivity))
    (by positivity : (0:ℝ) ≤ B)).trans bound
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d*N by positivity)
  rw [mul_assoc,←mul_assoc (N:ℝ),eq]
  have debt : (C:ℝ)*D = (N:ℝ) := by exact_mod_cast hd
  rw [←debt]
  convert mul_le_mul_of_nonneg_left upper (show 0 ≤ (C:ℝ) by positivity) using 1 <;> ring

theorem Point.unit_bound {c : ℕ} {s : Point} (h : s.ok c d) :
    ∀ X ∈ (s.list.map (Short.unit ((c:ℝ)/d))), |X| ≤ 1 := by
  intro X mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  have pos : 0 < (c:ℝ)/d+1 := by positivity
  have lo := div_nonneg (show 0 ≤ 2*(y+1) by linarith only [h.left y hy]) pos.le
  have hi := (div_le_iff₀ pos).mpr
    (show 2*(y+1) ≤ 2*((c:ℝ)/d+1) by linarith only [h.right y hy])
  unfold Short.unit
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

#print axioms target_bound
#print axioms Point.unit_bound
end D4.Seed
