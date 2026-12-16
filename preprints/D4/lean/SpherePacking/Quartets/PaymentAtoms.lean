import PaymentRoll

/-!
# Single edge and minor multipliers

The three types of multipliers are certified by small projection identities.
Their proofs apply to any nonzero positive denominators, with no restrictions
on the sign of the variables or on individual minors.
-/
namespace D4.Seed
open Six Six.Frac Physical
noncomputable section

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ
  v : ℝ
  t : ℝ

def Point.list (s : Point) := [s.x,s.y,s.z,s.u,s.v,s.t]
def Point.map (s : Point) (f : ℝ → ℝ) : Point :=
  ⟨f s.x,f s.y,f s.z,f s.u,f s.v,f s.t⟩
def Point.image (s : Point) (l : ℤ) (r m : ℕ) := s.map (Form.image l r m)
def Point.atP (s : Point) := atR s.x s.y s.z s.u s.v s.t
def Point.ok (s : Point) (c d : ℕ) :=
  Tuple.Shape ((c:ℝ)/d) s.x s.y s.z s.u s.v s.t
def Point.price (s : Point) (ps : List Frac) : ℝ :=
  24*(2:ℝ)^304 * s.atP (S4.sym4 (Quartet.Orbit.combine ps))

theorem Point.positive (s : Point) {ps : List Frac} (h : Quartet.Orbit.All ps) :
    0 ≤ s.price ps :=
  mul_nonneg (by positivity) (Quartet.Orbit.combine_pos h _ _ _ _ _ _)

inductive Atom
  | edge (i : Fin 6)
  | minor (i j k : Fin 6)
  | det

namespace Atom

def eval (s : Point) (c d : ℕ) : Atom → ℝ
  | .edge i => capSlack ((c:ℝ)/d) (var s.list i)
  | .minor i j k => det₃ (var s.list i) (var s.list j) (var s.list k)
  | .det => det₄ s.x s.y s.z s.u s.v s.t

def deg : Atom → ℕ
  | .edge _ => 2
  | .minor .. => 3
  | .det => 4

def den (d r : ℕ) : Atom → ℕ
  | .edge _ => d*r^2
  | .minor .. => r^3
  | .det => r^4

def spec (c d : ℕ) (l : ℤ) (r m : ℕ) : Atom → Form.Op
  | .edge i => Form.edge c d (Form.slab r) (Form.linear l m i)
  | .minor i j k => Form.tri (Form.slab r) (Form.linear l m i) (Form.linear l m j)
      (Form.linear l m k)
  | .det => Form.weight c d l r m .det4

def good (c d : ℕ) (l : ℤ) (r m : ℕ) (a : Atom) (p : Plan) : Bool :=
  let q := Form.run (a.spec c d l r m)
  decide (Fits 192 p.mass ∧ Fits 192 q.mass ∧
    p.projected 192 6 a.deg 0 = q.projected 192 6 a.deg 0)

variable {c d r m : ℕ} {l : ℤ} {p : Plan} {a : Atom}

theorem spec_eq (s : Point) (hd : 0 < d) (hm : 0 < m) :
    Form.Good (s.image l r m).list a.deg (a.spec c d l r m)
      ((a.den d r:ℝ) * a.eval s c d) := by
  have h : Form.RepresentsInputs l r m (s.image l r m).list s.x s.y s.z s.u s.v s.t :=
    Form.transformed l r hm _ _ _ _ _ _
  have H (i : Fin 6) :
      Form.Good (s.image l r m).list 1 (Form.linear l m i) (r * var s.list i) := by
    apply Form.linear_good h.1
    fin_cases i
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2
  have R : Form.Good (s.image l r m).list 1 (Form.slab r) r := by
    simpa using Form.slab_good r h.1
  cases a with
  | edge i => exact R.edge_bound hd (H i)
  | minor i j k =>
    simp only [deg,spec,den,eval,Nat.cast_pow]
    exact R.triangle (H i) (H j) (H k)
  | det =>
    have e := Form.weight_good (c:=c) h hd .det4
    rw [S4.det_eq] at e
    exact e

theorem good_eq (test : good c d l r m a p = true)
    (s : Point) (hd : 0 < d) (hm : 0 < m) :
    p.coord (s.image l r m).list 0 a.deg = (a.den d r:ℝ) * a.eval s c d := by
  unfold good at test
  rw [decide_eq_true_eq] at test
  exact (Plan.same_coord (xs:=(s.image l r m).list) rfl (by decide)
    test.1 test.2.1 test.2.2).trans (spec_eq s hd hm).run

end Atom
#print axioms Atom.good_eq
end
end D4.Seed
