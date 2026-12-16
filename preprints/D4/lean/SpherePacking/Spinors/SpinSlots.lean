import SpinGrade

/-! A tag in the final bidegree is determined by its lower slot and its
z-degree. Only the lower slot is needed after projection. -/
namespace D4.Spin.Digits
open Sparse

def unLo (p : Rad) (n : ℕ) : Exp :=
  let b := n % p.u
  let d := n / p.u % p.v
  let r := n / p.u / p.v % p.w
  let t := n / p.u / p.v / p.w
  ⟨p.left - (b + 2*r), b, p.right - (d + 2*t), d, 0⟩

theorem below {a m b n : ℕ} (ha : a < m) (hb : b < n) :
    a + m * b < m * n := by
  have h := Nat.mul_le_mul_left m hb
  rw [Nat.mul_succ] at h
  omega

theorem slot_lt {p : Rad} {b d r t : ℕ} (h₁ : b < p.u) (h₂ : d < p.v)
    (h₃ : r < p.w) (h₄ : t < p.t) : slot p b d r t < p.cells := by
  unfold slot Rad.cells
  simp only [Nat.mul_assoc]
  exact below h₁ (below h₂ (below h₃ h₄))

theorem cut {a m : ℕ} (ha : a < m) (b : ℕ) : (a + m*b)/m = b := by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,Nat.zero_add]

theorem unSlot {p : Rad} {b d r t : ℕ} (h₁ : b < p.u) (h₂ : d < p.v)
    (h₃ : r < p.w) :
    unLo p (slot p b d r t) = ⟨p.left-(b+2*r),b,p.right-(d+2*t),d,0⟩ := by
  simp only [unLo,slot,cut h₁,cut h₂,cut h₃,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,Nat.mod_eq_of_lt h₃]

theorem Rad.z_eq (p : Rad) : p.z = p.width * p.cells := by
  unfold Rad.z Rad.h Rad.r Rad.d Rad.b Rad.cells
  ring

theorem Rad.cells_pos (p : Rad) : 0 < p.cells := by
  unfold Rad.cells Rad.u Rad.v Rad.w Rad.t
  positivity

theorem Tag.pos_eq (p : Rad) (k : Tag) : k.pos p = p.width*k.lo p + p.z*k.e.z := by
  unfold Tag.pos Tag.lo slot Rad.h Rad.r Rad.d Rad.b
  ring

def fits (p : Rad) (k : Tag) := k.left = p.left ∧ k.right = p.right

theorem Tag.fits_lo {p : Rad} {k : Tag} (hk : fits p k) :
    k.lo p < p.cells ∧ unLo p (k.lo p) = k.e.erase := by
  simp only [fits,Tag.left,Tag.right] at hk
  have b : k.e.b < p.u := by unfold Rad.u; omega
  have d : k.e.d < p.v := by unfold Rad.v; omega
  have r : k.r < p.w := by unfold Rad.w; omega
  have t : k.t < p.t := by unfold Rad.t; omega
  refine ⟨slot_lt b d r t,?_⟩
  rw [Tag.lo,unSlot b d r]
  simp [Exp.erase]
  constructor <;> omega

theorem rowSlot_ok {p : Rad} {e : Exp} {s m i j : ℕ}
    (l : p.left = m+s-j) (r : p.right = m+j) (ok : legal s m i j e = true) :
    rowSlot p e < p.cells ∧ unLo p (rowSlot p e) = e ∧
    phase (e.b+e.d)*phase (e.b+e.d) = 1 := by
  simp only [legal,parityOK,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at ok
  let k : Tag := ⟨e,(p.left-(e.a+e.b))/2,(p.right-(e.c+e.d))/2⟩
  have hk : fits p k := by
    simp only [fits,Tag.left,Tag.right,k]
    omega
  have hs := Tag.fits_lo hk
  have he : e.erase = e := by
    have hz : e.z = 0 := by omega
    cases e
    simp [Exp.erase]
    exact hz.symm
  refine ⟨hs.1,hs.2.trans he,?_⟩
  have h : (e.b+e.d)%4 = 0 ∨ (e.b+e.d)%4 = 2 := by omega
  rcases h with h|h <;> simp [phase,h]

#print axioms rowSlot_ok
end D4.Spin.Digits
