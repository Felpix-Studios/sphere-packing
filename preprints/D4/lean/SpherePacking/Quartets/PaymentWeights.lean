import PaymentForms
import CreditWeights

/-! The same determinant and elementary multipliers as in the physical
score. If the variable supplied to a plan is y, the physical variable is
x with r*x = m*y - l. Each denominator is kept outside the plan. -/
namespace D4.Seed.Form
open D4.Physical
local infixl:65 " ⊹ " => plus
local infixl:65 " ⊖ " => minus
local infixl:70 " ⊙ " => times

def edge (c d : ℕ) (R a : Op) : Op :=
  (R ⊹ a) ⊙ (mulZ c R ⊖ mulZ d a)

def tri (R a b c : Op) : Op :=
  R ⊙ (R ⊙ R ⊖ a ⊙ a ⊖ b ⊙ b ⊖ c ⊙ c) ⊹ mulZ 2 (a ⊙ b ⊙ c)

def gram (R a b c e f g : Op) : Op :=
  let p := a ⊙ g
  let q := b ⊙ f
  let t := c ⊙ e
  (R ⊙ R) ⊙ (R ⊙ R ⊖ a ⊙ a ⊖ b ⊙ b ⊖ c ⊙ c ⊖ e ⊙ e ⊖ f ⊙ f ⊖ g ⊙ g) ⊹
    mulZ 2 (R ⊙ (a ⊙ b ⊙ e ⊹ a ⊙ c ⊙ f ⊹ b ⊙ c ⊙ g ⊹ e ⊙ f ⊙ g)) ⊹
    p ⊙ p ⊹ q ⊙ q ⊹ t ⊙ t ⊖ mulZ 2 (p ⊙ q ⊹ p ⊙ t ⊹ q ⊙ t)

def elem : List Op → ℕ → Op
  | [], 0 => id
  | [], _+1 => nil
  | _::_, 0 => id
  | x::xs, j+1 => elem xs (j+1) ⊹ x ⊙ elem xs j

def linear (l : ℤ) (m j : ℕ) :=
  if l = 0 then mulZ m (X j) else mulZ m (X j) ⊖ slab l

def weight (c d : ℕ) (l : ℤ) (r m : ℕ) (kind : S4.Kind) : Op :=
  let a := linear l m 0
  let b := linear l m 1
  let t := linear l m 2
  let e := linear l m 3
  let f := linear l m 4
  let g := linear l m 5
  let R := slab r
  match kind with
  | .one => id
  | .det4 => gram R a b t e f g
  | .es j => elem ([a,b,t,e,f,g].map (edge c d R)) j
  | .em j => elem [tri R a b e,tri R a t f,tri R b t g,tri R e f g] j

def degree : S4.Kind → ℕ
  | .one => 0
  | .det4 => 4
  | .es j => 2*j
  | .em j => 3*j

def denominator (d r : ℕ) : S4.Kind → ℕ
  | .one => 1
  | .det4 => r^4
  | .es j => (d*r^2)^j
  | .em j => (r^3)^j

variable {xs : List ℝ} {R a b t e f g : Op} {x y z u v w : ℝ}
  {c d r m : ℕ} {l : ℤ}

theorem Good.edge_bound (hd : 0 < d)
    (hR : Good xs 1 R r) (A : Good xs 1 a (r*x)) :
    Good xs 2 (edge c d R a) ((d*r^2:ℕ)*capSlack ((c:ℝ)/d) x) := by
  have h := (hR.plus A).times ((hR.mulZ c).minus (A.mulZ d))
  have hn : (d:ℝ) ≠ 0 := by positivity
  change Good xs 2 _ _ at h
  unfold edge capSlack
  convert h using 1
  push_cast
  field_simp

theorem Good.triangle
    (hR : Good xs 1 R r) (A : Good xs 1 a (r*x)) (B : Good xs 1 b (r*y))
    (T : Good xs 1 t (r*z)) :
    Good xs 3 (tri R a b t) ((r:ℝ)^3*det₃ x y z) := by
  have h := (hR.times ((((hR.times hR).minus (A.times A)).minus
    (B.times B)).minus (T.times T))).plus (((A.times B).times T).mulZ 2)
  unfold tri det₃
  convert h using 1
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem Good.determinant
    (hR : Good xs 1 R r) (A : Good xs 1 a (r*x)) (B : Good xs 1 b (r*y))
    (T : Good xs 1 t (r*z)) (E : Good xs 1 e (r*u))
    (F : Good xs 1 f (r*v)) (G : Good xs 1 g (r*w)) :
    Good xs 4 (gram R a b t e f g) ((r:ℝ)^4*det₄ x y z u v w) := by
  have P := A.times G
  have Q := B.times F
  have L := T.times E
  have N := ((((((hR.times hR).minus (A.times A)).minus (B.times B)).minus
    (T.times T)).minus (E.times E)).minus (F.times F)).minus (G.times G)
  have H := ((((A.times B).times E).plus ((A.times T).times F)).plus
    ((B.times T).times G)).plus ((E.times F).times G)
  have Z := (((((hR.times hR).times N).plus ((hR.times H).mulZ 2)).plus
    (P.times P)).plus (Q.times Q)).plus (L.times L)
  have h := Z.minus ((((P.times Q).plus (P.times L)).plus (Q.times L)).mulZ 2)
  unfold gram det₄
  convert h using 1
  push_cast
  ring

#print axioms Good.determinant
end D4.Seed.Form
