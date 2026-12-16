import CreditChebWord
import CreditChebOps

namespace D4.Seed.Spectral
open Unsigned

/-! Natural digits have a fixed bias M throughout permutations.
The local allowance b can be smaller than M. -/
inductive View (w M : ℕ) (t : Axis) : List Axis → ℕ → ℕ → ℕ → ℝ → Prop
  | nil {d b a : ℕ} (hz : ((a:ℤ)-M).natAbs*t.rate^d ≤ b) :
      View w M t [] d b a (((a:ℝ)-M)*t.val d)
  | zero {x : Axis} {xs : List Axis} {b z : ℕ} {u : ℝ}
      (h : View w M t xs 0 b z u) : View w M t (x::xs) 0 b z (x.val 0 * u)
  | step {x : Axis} {xs : List Axis} {d b p q : ℕ} {u v : ℝ}
      (hp : View w M t (x.next::xs) d (b/x.rate) p u)
      (hq : View w M t xs (d+1) b q v) :
      View w M t (x::xs) (d+1) b (Unsigned.join (bits w (xs.length+1) d) p q) (u+x.val 0*v)

variable {w M b d a c : ℕ} {t x y : Axis} {xs : List Axis} {z : ℤ} {u v : ℝ}

lemma View.signed (h : View w M t xs d b a u) :
    Word w t xs d b (dec w M xs.length d a) u := by
  induction h with
  | nil hz => simpa [Unsigned.dec_eq,fill] using (Word.nil (w:=w) hz)
  | @zero x xs b z u _ h =>
    simpa only [List.length_cons,show ∀ n, fill w M n 0 = M by intro n; cases n <;> rfl,
        dec] using (Word.zero (x:=x) h)
  | step _ _ A B =>
    simp only [List.length_cons] at A ⊢
    rw [dec_join]
    exact .step A B

lemma Word.view_exists (h : Word w t xs d b z u) (le : b ≤ M) :
    ∃ a, View w M t xs d b a u ∧ dec w M xs.length d a = z := by
  induction h with
  | @nil d b z hz =>
    have hp : 0 < t.rate^d := pow_pos t.pos _
    have h : z.natAbs ≤ M :=
      (Nat.mul_one z.natAbs).symm.le.trans ((Nat.mul_le_mul_left _ hp).trans (hz.trans le))
    let a := (z+(M:ℤ)).toNat
    have e : (a:ℤ)-M = z := by dsimp [a]; omega
    refine ⟨a,?_,e⟩
    rw [←e,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact .nil (by rw [e]; exact hz)
  | zero _ ih =>
    obtain ⟨a,h,e⟩ := ih le
    refine ⟨a,.zero h,?_⟩
    simp only [dec,show ∀ n, fill w M n 0 = M by intro n; cases n <;> rfl] at e ⊢
    exact e
  | @step x xs d b p q u v _ _ hp hq =>
    obtain ⟨p,P,rfl⟩ := hp ((Nat.div_le_self _ _).trans le)
    obtain ⟨q,Q,rfl⟩ := hq le
    exact ⟨_,.step P Q,dec_join _ _ _ _ _ _⟩

theorem Word.view (h : Word w t xs d b z u) (le : b ≤ M) :
    View w M t xs d b (enc w M xs.length d z) u := by
  obtain ⟨a,hv,rfl⟩ := h.view_exists le
  have e : enc w M xs.length d (dec w M xs.length d a) = a := by
    change ((a:ℤ) - _ + _).toNat = a
    rw [sub_add_cancel,Int.toNat_natCast]
  rw [e]
  exact hv

theorem View.small (h : View w M t xs d b a u) (le : b ≤ M) (hf : Fits w M) :
    a < 2^(bits w xs.length d) := by
  induction h with
  | @nil d b a hz =>
    have hp : 0 < t.rate^d := pow_pos t.pos _
    have e : ((a:ℤ)-M).natAbs ≤ M :=
      (Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ hp).trans (hz.trans le))
    simpa [bits,slots] using (show a ≤ 2*M by omega).trans_lt hf
  | zero _ ih =>
    simp only [List.length_cons, bits_zero]
    simpa [bits,slots,show ∀ n, slots n 0 = 1 by intro n; cases n <;> rfl] using ih le
  | @step x xs d b p q u v h g hl hr =>
    simp only [List.length_cons] at hl ⊢
    rw [bits_succ,pow_add,Unsigned.join_eq]
    have hh := Nat.mul_le_mul_left (2^bits w (xs.length+1) d) (hr le)
    rw [Nat.mul_succ] at hh
    have := hl ((Nat.div_le_self _ _).trans le)
    omega

def unitAxis (x : Axis) := ∀ k, |x.val k| ≤ 1

theorem View.charge (h : View w M t xs d b a u) (le : b ≤ M) (hf : Fits w M)
    (ht : unitAxis t) (ha : ∀ x ∈ xs, unitAxis x) :
    |u| ≤ (cost w M xs.length d a : ℝ) := by
  induction h with
  | @nil d b a hz =>
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (ht d)).trans ?_
    change |(a:ℝ)-M| ≤ (diff M a : ℝ)
    rw [←Int.cast_natCast,←Int.cast_natCast M,←Int.cast_sub,←Int.cast_abs]
    exact_mod_cast (show |(a:ℤ)-M| ≤ (diff M a:ℤ) by
      change |(a:ℤ)-M| ≤ (((a-M)+(M-a):ℕ):ℤ)
      exact abs_le.mpr ⟨by omega,by omega⟩)
  | @zero x xs b z u h ih =>
    simp only [List.forall_mem_cons] at ha
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ha.1 _)).trans ?_
    have e := ih le ha.2
    simp only [List.length_cons, cost,costHead]
    cases xs <;> simpa [cost,costHead] using e
  | @step x xs d b p q u v A B ip iq =>
    simp only [List.forall_mem_cons] at ha
    have h := A.small ((Nat.div_le_self _ _).trans le) hf
    have h1 := ip ((Nat.div_le_self _ _).trans le)
      (List.forall_mem_cons.mpr ⟨fun i => ha.1 (i+1),ha.2⟩)
    have h2 := iq le ha.2
    simp only [List.length_cons] at h h1 ⊢
    rw [cost,costHead,lo_join h,hi_join h,show ∀ p q, Nat.add p q = p+q from fun _ _ => rfl,Nat.cast_add]
    rw [cost] at h1
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha.1 _)).trans h2

#print axioms Word.view
#print axioms View.signed
#print axioms View.charge
end D4.Seed.Spectral
