import CountQBasis
import CountQSound
import CountBank

namespace D4.Credit.Triple.Q
open Finset

variable {w : ℕ} {x y z a b c : ℝ} {p q r : Q}

theorem Valid.unit (h : p.Valid w x y z a) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (Q.unit m n p).Valid w x y z (Short.unit ((m:ℝ)/n) a) := by
  have e := (((h.add one_valid).scale (2*n)).div (show 0 < m+n by omega)).sub one_valid
  refine (show _ = Short.unit ((m:ℝ)/n) a from ?_).symm ▸ e
  unfold Short.unit
  push_cast
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [show (m:ℝ)/n+1 = (m+n)/n by field_simp,div_div_eq_mul_div]
  ring

theorem Valid.cheb (h : p.Valid w x y z a) (n : ℕ) :
    (Q.cheb p n).Valid w x y z (Short.T n a) := by
  have e : (recur p p n).1.Valid w x y z (Short.T n a) ∧
      (recur p p n).2.Valid w x y z (Short.T (n+1) a) := by
    induction n with
    | zero => rw [Short.T_zero,Short.T_one]; exact ⟨one_valid,h⟩
    | succ n ih =>
      rw [Short.T_step]
      exact ⟨ih.2,by simpa only [recur,Nat.cast_ofNat] using (((h.scale 2).mul ih.2).sub ih.1)⟩
  exact e.1

theorem Valid.zonal (h : p.Valid w x y z a) (n : ℕ) :
    (Q.zonal p n).Valid w x y z (Short.zonal n a) := by
  have e : (recur p (Q.scale 2 p) n).1.Valid w x y z (Short.U n a) ∧
      (recur p (Q.scale 2 p) n).2.Valid w x y z (Short.U (n+1) a) := by
    induction n with
    | zero =>
      rw [Short.U_zero,Short.U_one]
      exact ⟨one_valid,by simpa only [recur,Nat.cast_ofNat] using h.scale 2⟩
    | succ n ih =>
      rw [Short.U_step]
      exact ⟨ih.2,by simpa only [recur,Nat.cast_ofNat] using (((h.scale 2).mul ih.2).sub ih.1)⟩
  unfold Short.zonal
  rw [← Nat.cast_succ]
  exact e.1.div (Nat.succ_pos n)

theorem Valid.solid (h : p.Valid w x y z a) (g : q.Valid w x y z b) (n : ℕ) :
    (Q.solid p q n).Valid w x y z (Zonal.solid 3 a b n) := by
  have e : (step p q n).1.Valid w x y z (Zonal.solid 3 a b n) ∧
      (step p q n).2.Valid w x y z (Zonal.solid 3 a b (n+1)) := by
    induction n with
    | zero => rw [Zonal.solid,Zonal.solid]; exact ⟨one_valid,h⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have t := (((h.mul ih.2).scale (2*n+3)).sub ((g.mul ih.1).scale (n+1))).div
        (show 0 < n+2 by omega)
      have eq : ((↑(2*n+3:ℕ) : ℝ) * (a * Zonal.solid 3 a b (n+1)) -
          ↑(n+1:ℕ) * (b * Zonal.solid 3 a b n)) / ↑(n+2:ℕ) =
            Zonal.solid 3 a b (n+2) := by
        rw [Zonal.solid,Zonal.alpha,Zonal.beta]
        push_cast
        rw [show (3:ℝ)+(n+1)-2 = n+2 by ring]
        ring
      rw [eq] at t
      exact t
  exact e.1

theorem reduced_valid (n : ℕ) (h : p.Valid w x y z a) (g : q.Valid w x y z b)
    (t : r.Valid w x y z c) :
    (reduced n p q r).Valid w x y z (Physical.angularKernel n a b c) := by
  rw [Physical.angularKernel,pow_two,pow_two]
  exact (t.sub (h.mul g)).solid ((one_valid.sub (h.mul h)).mul (one_valid.sub (g.mul g))) n

theorem leg_valid (k m : ℕ) {n : ℕ} (hn : 0 < n) (h : p.Valid w x y z a)
    (s : Bool) (i : ℕ) :
    (leg k m n p s i).Valid w x y z (Block.leg k ((m:ℝ)/n) a s i) := by
  by_cases l : i < 9-k <;> cases s <;> simp only [leg,Block.leg,l,Bool.false_eq_true,if_false,if_true]
  · exact (h.unit m hn).solid one_valid i
  · exact zero_valid
  · exact zero_valid
  · exact (h.unit m hn).solid one_valid _

theorem entry_valid (g : Array ℤ) (i j : ℕ) :
    (entry g i j).Valid w x y z (Table.value Block.den g i j) := by
  rw [Table.value,show Block.den = ((2^192 : ℕ) : ℝ) by norm_num [Block.den]]
  exact const_valid (Table.get g i j) (by decide)

theorem form_valid (n : ℕ) (g : Array ℤ) {u v : ℕ → Q} {f h : ℕ → ℝ}
    (h₁ : ∀ i, (u i).Valid w x y z (f i)) (h₂ : ∀ j, (v j).Valid w x y z (h j)) :
    (form n g u v).Valid w x y z (Block.form n g f h) := by
  rw [Block.form]
  apply sum_valid
  intro i
  simp_rw [mul_assoc,← mul_sum]
  exact (h₁ i).mul (sum_valid n fun j => (h₂ j).mul (entry_valid g i j))

theorem transverse_valid (size : ℕ → ℕ) (F : Block.Bank) {cx dx cy dy : ℕ}
    (rx : 0 < dx) (ry : 0 < dy) (s t : Bool) (h : p.Valid w x y z a)
    (g : q.Valid w x y z b) (k : r.Valid w x y z c) :
    (transverse size F cx dx cy dy s t p q r).Valid w x y z
      (Block.transverse size F ((cx:ℝ)/dx) ((cy:ℝ)/dy) s t a b c) := by
  exact sum_valid 9 fun i => (reduced_valid i h g k).mul
    (form_valid _ _ (leg_valid _ _ rx h s) (leg_valid _ _ ry g t))

theorem global_valid (F : Block.Bank) (s t : Bool) (h : p.Valid w x y z a) :
    (global F s t p).Valid w x y z (Block.global F s t a) := by
  simp only [Block.global,Block.pairFormEq]
  exact sum_valid 16 fun i => (h.zonal (i+1)).mul (entry_valid _ _ _)

#print axioms Valid.solid
#print axioms Valid.cheb
#print axioms transverse_valid
#print axioms global_valid
end D4.Credit.Triple.Q
