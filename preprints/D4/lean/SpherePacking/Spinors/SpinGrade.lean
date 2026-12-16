import SpinPack

/-! Uncollected integral polynomials. The two extra exponents track
the missing pairs of powers in a specified bidegree. -/
noncomputable section
namespace D4.Spin.Digits
open Sparse

structure Tag where
  e : Exp
  r : ℕ
  t : ℕ

abbrev Terms := List (Tag × ℤ)

def Tag.left (k : Tag) : ℤ := k.e.a + k.e.b + 2*(k.r:ℤ)
def Tag.right (k : Tag) : ℤ := k.e.c + k.e.d + 2*(k.t:ℤ)

def Tag.lo (p : Rad) (k : Tag) : ℕ := slot p k.e.b k.e.d k.r k.t
def Tag.pos (p : Rad) (k : Tag) : ℕ :=
  p.b*k.e.b + p.d*k.e.d + p.r*k.r + p.h*k.t + p.z*k.e.z

def Tag.add (k j : Tag) : Tag := ⟨k.e.plus j.e,k.r+j.r,k.t+j.t⟩

def tagPoly (q : Terms) : Poly := q.map fun u => (u.1.e,u.2)
def mass (q : Terms) := (q.map fun u => u.2.natAbs).sum
def grade (l r : ℤ) (q : Terms) : Prop :=
  ∀ u ∈ q, u.1.left = l ∧ u.1.right = r

def pack (p : Rad) (q : Terms) : ℤ :=
  (q.map fun u => u.2 * 2 ^ u.1.pos p).sum

abbrev Func := Coord → ℂ → ℂ
def Rep (p : Rad) (l r : ℤ) (v : ℤ) (w : ℕ) (F : Func) : Prop :=
  ∃ q : Terms, grade l r q ∧ mass q ≤ w ∧ pack p q = v ∧
    ∀ x z, eval x z (tagPoly q) = F x z

variable {p : Rad} {l r v v' : ℤ} {w w' : ℕ} {F G : Func}

theorem Rep.coerce (h : Rep p l r v w F) {l' r' : ℤ}
    (hl : l = l') (hr : r = r') (hv : v = v') (hw : w ≤ w')
    (hf : ∀ (x : Coord) (z : ℂ), F x z = G x z) : Rep p l' r' v' w' G := by
  subst l' r' v'
  obtain ⟨q,hg,hm,hp,he⟩ := h
  exact ⟨q,hg,hm.trans hw,hp,fun x z => (he x z).trans (hf x z)⟩

theorem Rep.zero (p : Rad) (l r : ℤ) : Rep p l r 0 0 (fun _ _ => 0) :=
  ⟨[],by simp [grade],Nat.le_refl _, rfl,fun _ _ => rfl⟩

theorem Rep.one (p : Rad) : Rep p 0 0 1 1 (fun _ _ => 1) := by
  refine ⟨[(⟨⟨0,0,0,0,0⟩,0,0⟩,1)],?_,?_,?_,?_⟩
  · simp [grade,Tag.left,Tag.right]
  · simp [mass]
  · simp [pack,Tag.pos]
  · exact fun x z => eval_one x z

theorem sumLeft {α R : Type} [Semiring R] (a : R) (q : List α) (f : α → R) :
    a * (q.map f).sum = (q.map fun u => a * f u).sum := by
  induction q with
  | nil => simp
  | cons x q ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem sumRight {α R : Type} [Semiring R] (a : R) (q : List α) (f : α → R) :
    (q.map f).sum * a = (q.map fun u => f u * a).sum := by
  induction q with
  | nil => simp
  | cons x q ih => simp only [List.map_cons,List.sum_cons,add_mul,ih]

theorem Rep.add (h : Rep p l r v w F) (k : Rep p l r v' w' G) :
    Rep p l r (v+v') (w+w') (fun x z => F x z + G x z) := by
  obtain ⟨u,hu,mu,rfl,eu⟩ := h
  obtain ⟨t,ht,mt,rfl,et⟩ := k
  refine ⟨u++t,?_,?_,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hu a) (ht a)
  · simpa [mass] using Nat.add_le_add mu mt
  · simp [pack]
  · intro x z
    dsimp only
    rw [← eu,← et]
    simp [tagPoly,eval,apply]

theorem Rep.num (a : ℤ) (h : Rep p l r v w F) :
    Rep p l r (a*v) (a.natAbs*w) (fun x z => a * F x z) := by
  obtain ⟨u,hu,mu,rfl,eu⟩ := h
  refine ⟨u.map (fun y => (y.1,a*y.2)),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hu b hb
  · simpa [mass,List.map_map,Function.comp_def,Int.natAbs_mul,sumLeft] using
      Nat.mul_le_mul_left a.natAbs mu
  · simp [pack,Function.comp_def,mul_assoc,sumLeft]
  · intro x z
    dsimp only
    rw [← eu]
    simp [tagPoly,eval,apply,Function.comp_def,mul_assoc,sumLeft]

theorem Rep.sub (h : Rep p l r v w F) (k : Rep p l r v' w' G) :
    Rep p l r (v-v') (w+w') (fun x z => F x z - G x z) :=
  (h.add (k.num (-1))).coerce rfl rfl (by ring) (by simp) (by intros; push_cast; ring)

theorem Rep.mul (a : Tag) (h : Rep p l r v w F) :
    Rep p (l+a.left) (r+a.right) (sw (a.pos p) v) w
      (fun x z => mono x z a.e * F x z) := by
  obtain ⟨u,hu,mu,rfl,eu⟩ := h
  refine ⟨u.map (fun y => (a.add y.1,y.2)),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    obtain ⟨h₁,h₂⟩ := hu b hb
    simp only [Tag.left,Tag.right,Tag.add,Exp.plus,Nat.cast_add] at h₁ h₂ ⊢
    constructor <;> omega
  · simpa [mass,Function.comp_def] using mu
  · have sum (b : Tag) : (a.add b).pos p = b.pos p + a.pos p := by
      unfold Tag.pos Tag.add Exp.plus
      dsimp
      ring
    simp only [pack,List.map_map,Function.comp_def,sum,pow_add,← mul_assoc,sw,Int.shiftLeft_eq,
      sumRight]
  · intro x z
    dsimp only
    rw [← eu]
    simp only [tagPoly,eval,apply,List.map_map,Function.comp_def,Tag.add,mono_plus,sumLeft]
    congr 1
    exact List.map_congr_left fun _ _ => by ring

#print axioms Rep.mul
end D4.Spin.Digits
