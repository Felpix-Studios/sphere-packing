import CountQBasisSound
import CountSlack

/-! Change a sparse face at the three affine coordinates.
The last three arguments of the face all equal one. -/
namespace D4.Credit.Triple.Q
open Six

def sparse (a b c : Q) : Poly → Q
  | [] => 0
  | (e,n)::ps => const n * ((a ^ e.u)*(b ^ e.v)*(c ^ e.a)) + sparse a b c ps

def signedFace (w m n : ℕ) (s : Frac) : Q :=
  sparse (unit m n (X w)) (unit m n (Y w)) (unit m n (Z w)) s.p / s.d

variable {w m n : ℕ} {x y z u v t : ℝ} {a b c : Q}

theorem int_valid (n : ℤ) : (const n).Valid w x y z (n:ℝ) := by
  simpa only [Nat.cast_one,div_one] using
    const_valid (w:=w) (x:=x) (y:=y) (z:=z) n Nat.zero_lt_one

theorem sparse_valid (h : a.Valid w x y z u) (g : b.Valid w x y z v)
    (k : c.Valid w x y z t) (p : Poly) :
    (sparse a b c p).Valid w x y z (eval u v t 1 1 1 p) := by
  induction p with
  | nil => exact zero_valid
  | cons f ps ih =>
    obtain ⟨e,n⟩ := f
    rw [eval_cons]
    simp only [mono,one_pow,mul_one]
    exact ((int_valid n).mul (((h.pow _).mul (g.pow _)).mul (k.pow _))).add ih

theorem face_valid (s : Frac) (m : ℕ) (hn : 0 < n) :
    (signedFace w m n s).Valid w x y z
      (Formula.face (Formula.change₃ m n m n s) x y z) := by
  rw [Formula.face,Formula.change₃_eq _ _ _ _ _ _ hn hn]
  exact (sparse_valid (x_valid.unit m hn) (y_valid.unit m hn)
    (z_valid.unit m hn) s.p).div s.pos

#print axioms face_valid
end D4.Credit.Triple.Q
