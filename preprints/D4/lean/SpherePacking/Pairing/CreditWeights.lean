import CreditSwap
import SpinBuckets

/-! # Exact S4 weights for quartets
Each old and revised certificate uses twelve multiplier groups:
one, the full Gram determinant, six elementary edge functions and
four elementary triangle functions. The edge cap remains a parameter.
-/
namespace D4.S4
open Six Six.Frac

inductive Kind where
  | one
  | det4
  | es (k : ℕ)
  | em (k : ℕ)

def cube := [ofInt X0,ofInt X1,ofInt X2,ofInt X3,ofInt X4,ofInt X5]
def slack (c d : ℕ) (x : Frac) := (1+x)*(const c d-x)
def tri (x y z : Frac) := 1-x*x-y*y-z*z+times 2 (x*y*z)

def mins (x y z u v w : Frac) :=
  [tri x y u,tri x z v,tri y z w,tri u v w]

def det (x y z u v w : Frac) :=
  let p := x*w
  let q := y*v
  let r := z*u
  1-x*x-y*y-z*z-u*u-v*v-w*w +
    times 2 (x*y*u+x*z*v+y*z*w+u*v*w) +
    p*p+q*q+r*r-times 2 (p*q+p*r+q*r)

def elem : List Frac → ℕ → Frac
  | [], n => if n=0 then 1 else 0
  | _::_, 0 => 1
  | x::xs, n+1 => elem xs (n+1) + x * elem xs n

def Kind.weight (g : Kind) (c d : ℕ) :=
  match g with
  | .one => 1
  | .det4 => det (ofInt X0) (ofInt X1) (ofInt X2) (ofInt X3) (ofInt X4) (ofInt X5)
  | .es k => elem (cube.map (slack c d)) k
  | .em k => elem (mins (ofInt X0) (ofInt X1) (ofInt X2) (ofInt X3) (ofInt X4) (ofInt X5)) k

def multiply (p q : Frac) : Frac :=
  ⟨Buckets.times 131071 p.p q.p,p.d*q.d,Nat.mul_pos p.pos q.pos⟩

noncomputable section
open Physical D4.Tuple
variable (x y z u v w : ℝ)
set_option maxHeartbeats 600000

theorem multiply_eq (p q : Frac) :
    atR x y z u v w (multiply p q) = atR x y z u v w p * atR x y z u v w q := by
  simp only [atR,multiply,Buckets.eval_times,Nat.cast_mul,div_mul_div_comm]

theorem slack_eq {c d : ℕ} (h : 0 < d) (t : Frac) :
    atR x y z u v w (slack c d t) = capSlack ((c:ℝ)/d) (atR x y z u v w t) := by
  simp [slack,mul_eq,add_eq,sub_eq,num_eq,const_eq _ _ _ _ _ _ _ _ h,capSlack]

theorem tri_eq (a b c : Frac) :
    atR x y z u v w (tri a b c) =
      det₃ (atR x y z u v w a) (atR x y z u v w b) (atR x y z u v w c) := by
  simp only [tri,add_eq,sub_eq,mul_eq,times_eq,num_eq,det₃]
  push_cast
  ring

theorem elem_eq (xs : List Frac) (j : ℕ) :
    atR x y z u v w (elem xs j) = elementary (xs.map (atR x y z u v w)) j := by
  induction xs generalizing j with
  | nil => cases j <;> simp [elem,elementary,num_eq]
  | cons x xs ih => cases j <;> simp [elem,elementary,mul_eq,add_eq,num_eq,ih]

theorem det_eq (c d : ℕ) :
    atR x y z u v w (Kind.det4.weight c d) = det₄ x y z u v w := by
  simp only [Kind.weight,det,det₄,mul_eq,sub_eq,add_eq,num_eq,times_eq,ofInt_eq,
    eval_X0,eval_X1,eval_X2,eval_X3,eval_X4,eval_X5]
  push_cast
  ring

theorem es_eq {c d : ℕ} (h : 0 < d) (j : ℕ) :
    atR x y z u v w ((Kind.es j).weight c d) =
      elementary ([x,y,z,u,v,w].map (capSlack ((c:ℝ)/d))) j := by
  simp only [Kind.weight,cube,elem_eq,List.map_cons,List.map_nil,slack_eq _ _ _ _ _ _ h,
    ofInt_eq,eval_X0,eval_X1,eval_X2,eval_X3,eval_X4,eval_X5]

theorem em_eq (c d j : ℕ) :
    atR x y z u v w ((Kind.em j).weight c d) = elementary (minors x y z u v w) j := by
  simp only [Kind.weight,elem_eq,mins,minors,List.map_cons,List.map_nil,tri_eq,ofInt_eq,
    eval_X0,eval_X1,eval_X2,eval_X3,eval_X4,eval_X5]

theorem Kind.pos {c d : ℕ} (g : Kind) (h : 0 < d)
    (r : Shape ((c:ℝ)/d) x y z u v w) : 0 ≤ atR x y z u v w (g.weight c d) := by
  cases g with
  | one => simp [weight,num_eq]
  | det4 => rw [det_eq]; exact r.det
  | es k => rw [es_eq _ _ _ _ _ _ h]; exact r.edges k
  | em k => rw [em_eq]; exact r.minors k

#print axioms Kind.pos
#print axioms multiply_eq
end
end D4.S4
