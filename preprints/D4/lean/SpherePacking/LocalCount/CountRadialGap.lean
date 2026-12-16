import CountBasis
import CountCompact

/-! Interval sums of squares for the pair-separation multiplier.
    A block has a symmetric Bernstein weight in both inward variables.
    No inequality is assumed of an individual rounded coefficient. -/
namespace D4
open Six Frac

def Packed.Matrix.quad (m : Packed.Matrix) (v : ℕ → Frac) :=
  Frac.form m.n (Packed.values m.g) v v

namespace Radial

def s := ofInt X0
def b := ofInt X1
def e := ofInt X2

def bern (n i : ℕ) (x : Frac) := times ↑(n.choose i) (x^(n-i) * (1-x)^i)

structure Charge where
  i : ℕ
  j : ℕ
  A : Packed.Matrix
  B : Packed.Matrix

def Charge.ok (q : Charge) := q.A.ok && q.B.ok

def Charge.interval (q : Charge) (x : Frac) :=
  q.A.quad (cheb x) + (1-x^2)*q.B.quad (cheb x)

def Charge.weight (q : Charge) :=
  bern 7 q.i b * bern 7 q.j e +
    (if q.i = q.j then 0 else bern 7 q.j b * bern 7 q.i e)

def Charge.payment (q : Charge) (x : Frac) := q.interval x * q.weight

def mulSum (C : List Charge) (x : Frac) := Frac.many (C.map fun q => q.payment x)

def locate (side : Bool) : Frac :=
  if side then 8*s-5 else (4*s+1).divide 3

noncomputable section

def ev (t y z : ℝ) := atR t y z 1 1 1

theorem vars (t y z : ℝ) : ev t y z s = t ∧ ev t y z b = y ∧ ev t y z e = z := by
  simp [ev,s,b,e,ofInt_eq,eval_X0,eval_X1,eval_X2]

theorem locate_range {t : ℝ} (y z : ℝ) (side : Bool)
    (lo : (if side then (1:ℝ)/2 else -1) ≤ t) (hi : t ≤ (if side then (3:ℝ)/4 else 1/2)) :
    -1 ≤ ev t y z (locate side) ∧ ev t y z (locate side) ≤ 1 := by
  have p := (vars t y z).1
  unfold ev at *
  cases side <;> simp only [locate,Bool.false_eq_true,if_true,if_false,
    divide_eq _ _ _ _ _ _ _ (by decide : 0 < 3),sub_eq,mul_eq,add_eq,num_eq,p] at *
  all_goals push_cast; constructor <;> linarith only [lo,hi]

theorem quad_pos (t y z : ℝ) {m : Packed.Matrix} (h : m.ok = true) (v : ℕ → Frac) :
    0 ≤ ev t y z (m.quad v) := by
  rw [ev,Packed.Matrix.quad,form_eq]
  exact Packed.Matrix.psd h (fun i => ev t y z (v i))

lemma bern_nonneg (t y z : ℝ) (n i : ℕ) (x : Frac)
    (lo : 0 ≤ ev t y z x) (hi : ev t y z x ≤ 1) :
    0 ≤ ev t y z (bern n i x) := by
  unfold ev at *
  rw [bern,times_eq,mul_eq,power_eq,power_eq,sub_eq,num_eq]
  push_cast
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg lo _) (pow_nonneg (sub_nonneg.mpr hi) _))

theorem Charge.pos {q : Charge} (good : q.ok = true) {t y z : ℝ}
    (ly : 0 ≤ y) (hy : y ≤ 1) (lz : 0 ≤ z) (hz : z ≤ 1) {x : Frac}
    (loc : -1 ≤ ev t y z x ∧ ev t y z x ≤ 1) :
    0 ≤ ev t y z (q.payment x) := by
  rw [ok,Bool.and_eq_true] at good
  have bp (i) : 0 ≤ ev t y z (bern 7 i b) :=
    bern_nonneg _ _ _ _ _ _ (by rwa [(vars t y z).2.1]) (by rwa [(vars t y z).2.1])
  have ep (i) : 0 ≤ ev t y z (bern 7 i e) :=
    bern_nonneg _ _ _ _ _ _ (by rwa [(vars t y z).2.2]) (by rwa [(vars t y z).2.2])
  have w : 0 ≤ ev t y z q.weight := by
    rw [weight,ev,add_eq,mul_eq]
    refine add_nonneg (mul_nonneg (bp _) (ep _)) ?_
    split
    · simp [num_eq]
    · rw [mul_eq]; exact mul_nonneg (bp _) (ep _)
  have g : 0 ≤ 1 - (ev t y z x)^2 := by nlinarith only [loc.1,loc.2]
  rw [payment,ev,mul_eq,interval,add_eq,mul_eq,sub_eq,num_eq,power_eq]
  push_cast
  exact mul_nonneg (add_nonneg (quad_pos t y z good.1 _)
    (mul_nonneg g (quad_pos t y z good.2 _))) w

theorem paid {C : List Charge} (good : C.all Charge.ok = true) {t y z : ℝ}
    (ly : 0 ≤ y) (hy : y ≤ 1) (lz : 0 ≤ z) (hz : z ≤ 1) {x : Frac}
    (loc : -1 ≤ ev t y z x ∧ ev t y z x ≤ 1) : 0 ≤ ev t y z (mulSum C x) := by
  rw [ev,mulSum,many_eq]
  refine List.sum_nonneg ?_
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact Charge.pos (List.all_eq_true.mp good _ hq) ly hy lz hz loc

#print axioms locate_range
#print axioms paid
end
end Radial
end D4
