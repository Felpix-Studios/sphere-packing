import CountSeedDecode

namespace D4.Seed
variable {w d b k a : ℕ} {z : ℤ} {V : ℝ} {xs : List ℝ}

/-- Direct bound on a polynomial using its exact simplex support. -/
theorem Rep.unit_bound (h : Rep w xs d b z V)
    (unit : ∀ x ∈ xs, |x| ≤ 1) : |V| ≤ (slots xs.length d:ℝ) * b := by
  induction h with
  | @nil d b z h =>
    have p : |(z:ℝ)| ≤ (b:ℝ) := by
      have H : |z| ≤ (b:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast h
      exact_mod_cast H
    simpa [slots] using p
  | @zero x xs b z h =>
    have p : |(z:ℝ)| ≤ (b:ℝ) := by
      have H : |z| ≤ (b:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast h
      exact_mod_cast H
    simpa [slots] using p
  | @step x xs d b p q u v P Q ih jh =>
    have A := ih unit
    have B := jh (fun y hy => unit y (List.mem_cons_of_mem _ hy))
    have X := unit x (List.mem_cons_self ..)
    have C : |x*u| ≤ |u| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right X (abs_nonneg u)
    simp only [List.length_cons] at A ⊢
    rw [slots_succ,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (C.trans A) B)

theorem Rep.clip_bound {x y t u v r : ℝ}
    (h : Rep w [x,y,t,u,v,r] d b z V) (hw : k < w)
    (hb : Fits w b) (hk : Fits w (2^k)) (hz : clip w k 6 d z = z)
    (unit : ∀ X ∈ [x,y,t,u,v,r], |X| ≤ 1) :
    |V| ≤ ((slots 6 d * 2^k:ℕ):ℝ) := by
  have H := decode_rep x y t u v r hw d z
  rw [hz] at H
  rw [h.unique H (by omega) hb hk,Nat.cast_mul]
  exact H.unit_bound unit

theorem Rep.fee_bound {x y t u v r : ℝ} {D : ℕ}
    (h : Rep w [x,y,t,u,v,r] d b z ((D:ℝ)*V)) (hw : k < w)
    (hb : Fits w b) (hk : Fits w (2^k)) (hz : clip w k 6 d z = z)
    (hd : 0 < D) (ha : 0 < a) (check : slots 6 d * 2^k * a ≤ D)
    (unit : ∀ X ∈ [x,y,t,u,v,r], |X| ≤ 1) :
    V ≤ 1/(a:ℝ) := by
  have bound := h.clip_bound hw hb hk hz unit
  have ht : ((slots 6 d * 2^k:ℕ):ℝ)*a ≤ D := by exact_mod_cast check
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ) by positivity)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans bound) (by positivity)).trans ht

#print axioms Rep.fee_bound
end D4.Seed
