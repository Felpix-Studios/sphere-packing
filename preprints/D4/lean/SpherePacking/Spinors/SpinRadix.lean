import SpinPackLists
import CreditCodeSound

/-!
# Checked radix evaluation in the two radial variables

The representation records two individual degree caps and a bound for
the absolute sum of coefficients. The intermediate arithmetic uses no
rounding and may temporarily have carries. The zero test is sound when
both degrees fit and the final bound is below the radix.
-/

namespace D4.Kernel.Pack
open Finset
set_option maxHeartbeats 1400000

inductive Rad (w : ℕ) (u v : ℝ) : ℕ → ℕ → ℕ → ℤ → ℝ → Prop
  | mono (i j : ℕ) (c : ℤ) : Rad w u v i j c.natAbs (code w i j c) ((c:ℝ) * u^i * v^j)
  | add {i j b c : ℕ} {p q : ℤ} {x y : ℝ} :
    Rad w u v i j b p x → Rad w u v i j c q y → Rad w u v i j (b+c) (p+q) (x+y)
  | weaken {i j b i' j' b' : ℕ} {p : ℤ} {x : ℝ} :
    Rad w u v i j b p x → i ≤ i' → j ≤ j' → b ≤ b' → Rad w u v i' j' b' p x

variable {w i j k l b c : ℕ} {u v x y : ℝ} {p q : ℤ}

theorem code_eq (w i j : ℕ) (c : ℤ) :
    code w i j c = c * ((2:ℤ)^w)^(i+9*j) := by
  change c <<< (w*(i+9*j)) = _
  rw [Int.shiftLeft_eq,pow_mul]

theorem Rad.zero (w : ℕ) (u v : ℝ) (i j : ℕ) : Rad w u v i j 0 0 0 := by
  simpa [code_eq] using Rad.mono (w:=w) (u:=u) (v:=v) i j 0

theorem Rad.scalar (w : ℕ) (u v : ℝ) (c : ℤ) : Rad w u v 0 0 c.natAbs c c := by
  simpa [code_eq] using Rad.mono (w:=w) (u:=u) (v:=v) 0 0 c

theorem Rad.timesMono (h : Rad w u v i j b p x) (k l : ℕ) (a : ℤ) :
    Rad w u v (i+k) (j+l) (b*a.natAbs) (p*code w k l a) (x*((a:ℝ)*u^k*v^l)) := by
  induction h with
  | mono i j c =>
    have eq : code w i j c * code w k l a = code w (i+k) (j+l) (c*a) := by
      rw [code_eq,code_eq,code_eq,show i+k+9*(j+l)=i+9*j+(k+9*l) by omega,pow_add]
      ring
    rw [eq,← Int.natAbs_mul]
    convert Rad.mono (w:=w) (u:=u) (v:=v) (i+k) (j+l) (c*a) using 1
    simp only [Int.cast_mul,pow_add]
    ring
  | add _ _ f g => rw [add_mul,add_mul,add_mul]; exact .add f g
  | weaken _ hi hj hb ih =>
    exact .weaken ih (Nat.add_le_add_right hi _) (Nat.add_le_add_right hj _)
      (Nat.mul_le_mul_right _ hb)

theorem Rad.mul (h : Rad w u v i j b p x) (r : Rad w u v k l c q y) :
    Rad w u v (i+k) (j+l) (b*c) (p*q) (x*y) := by
  induction r with
  | mono k l a => exact h.timesMono k l a
  | add _ _ f g => rw [mul_add,mul_add,mul_add]; exact .add f g
  | weaken _ hi hj hb ih =>
    exact .weaken ih (Nat.add_le_add_left hi _) (Nat.add_le_add_left hj _)
      (Nat.mul_le_mul_left _ hb)

theorem Rad.scale (h : Rad w u v i j b p x) (a : ℤ) :
    Rad w u v i j (a.natAbs*b) (a*p) ((a:ℝ)*x) := by
  simpa using (Rad.scalar w u v a).mul h

theorem Rad.pow (h : Rad w u v i j b p x) (k : ℕ) :
    Rad w u v (i*k) (j*k) (b^k) (p^k) (x^k) := by
  induction k with
  | zero => simpa using Rad.scalar w u v 1
  | succ k ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h

theorem Rad.read (h : Rad w u v i j b p x) (hi : i < 9) (hj : j < 9) :
    ∃ f : ℕ → ℤ, (∀ a, (f a).natAbs ≤ b) ∧
      p = ∑ a ∈ range 81, f a * ((2:ℤ)^w)^a ∧
      x = ∑ a ∈ range 81, (f a:ℝ) * (u^(a%9) * v^(a/9)) := by
  induction h with
  | mono i j c =>
    let k := i+9*j
    have hk : k ∈ range 81 := mem_range.mpr (by unfold k; omega)
    have a : k%9=i := by unfold k; omega
    have d : k/9=j := by unfold k; omega
    refine ⟨fun t => if k=t then c else 0, fun t => by dsimp; split <;> simp, ?_, ?_⟩
    · simp [ite_mul,hk,code_eq,k]
    · simp [ite_mul,hk,a,d,mul_assoc]
  | add _ _ ih jh =>
    obtain ⟨f,hf,rfl,rfl⟩ := ih hi hj
    obtain ⟨g,hg,rfl,rfl⟩ := jh hi hj
    refine ⟨fun t => f t + g t, fun t =>
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf t) (hg t)),?_,?_⟩ <;>
      simp [add_mul,sum_add_distrib]
  | weaken _ a d b ih =>
    obtain ⟨f,hf,e,g⟩ := ih (a.trans_lt hi) (d.trans_lt hj)
    exact ⟨f,fun t => (hf t).trans b,e,g⟩

theorem Rad.vanish (h : Rad w u v 8 8 b 0 x) (hb : b < 2^w) : x = 0 := by
  obtain ⟨f,hf,p,e⟩ := h.read (by decide) (by decide)
  have g := D4.Credit.Triple.radix_unique ((2:ℤ)^w) (by positivity) 81 f
    (fun i _ => (hf i).trans_lt (by simpa [Int.natAbs_pow] using hb)) p.symm
  rw [e]
  exact sum_eq_zero fun i hi => by rw [g i (mem_range.mp hi),Int.cast_zero,zero_mul]

#print axioms Rad.vanish
#print axioms Rad.mul
end D4.Kernel.Pack
