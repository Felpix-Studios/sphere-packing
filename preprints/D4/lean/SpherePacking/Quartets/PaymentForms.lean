import CountSeedAction

/-!
# Graded expressions for integer multipliers

A form builds a Horner plan by modifying its single input. A product of
forms is composition. The semantic invariant checks the homogeneous degree
at every step. The final multiplication will use a smaller plan checked
by its projected coefficients.
-/
namespace D4.Seed
namespace Form
open Plan

abbrev Op := Plan → Plan

def rescale (c : ℤ) : Plan → Plan
  | .term i k => .term i (c*k)
  | .mul j p => .mul j (rescale c p)
  | .add p q => .add (rescale c p) (rescale c q)
  | .keep m p => .keep m (rescale c p)

def plus (f g : Op) : Op := fun p => .add (f p) (g p)
def times (f g : Op) : Op := fun p => f (g p)
def mulZ (c : ℤ) (f : Op) : Op := fun p => rescale c (f p)
def minus (f g : Op) : Op := plus f (mulZ (-1) g)
def X (j : ℕ) : Op := fun p => .mul j p
def slab (k : ℤ) : Op := mulZ k (X 6)
def nil : Op := fun _ => .term 0 0
def run (f : Op) := f (.term 0 1)

variable {xs : List ℝ} {f g : Op} {u v : ℝ} {d k : ℕ}

def Good (xs : List ℝ) (d : ℕ) (f : Op) (v : ℝ) : Prop :=
  ∀ (p : Plan) (t : ℕ), (f p).coord xs 0 (t+d) = v*p.coord xs 0 t

lemma rescale_coord (c : ℤ) (p : Plan) (t : ℕ) :
    (rescale c p).coord xs 0 t = (c:ℝ)*p.coord xs 0 t := by
  induction p generalizing t with
  | term i k =>
    cases t <;> simp [rescale,coord, mul_ite]
  | add p q ih jq => simp only [rescale,coord,ih,jq,mul_add]
  | mul j p ih =>
    cases t <;> simp [rescale,coord,ih,mul_left_comm]
  | keep m p ih => simp [rescale,coord,ih,mul_ite]

theorem Good.plus (a : Good xs d f u) (b : Good xs d g v) :
    Good xs d (plus f g) (u+v) := by
  intro p t
  simp only [Form.plus,coord,a p t,b p t,add_mul]

theorem Good.times (a : Good xs d f u) (b : Good xs k g v) :
    Good xs (d+k) (times f g) (u*v) := by
  intro p t
  rw [Form.times,Nat.add_comm d k,←Nat.add_assoc,a (g p),b p,mul_assoc]

theorem Good.mulZ (c : ℤ) (a : Good xs d f u) :
    Good xs d (mulZ c f) (c*u) := by
  intro p t
  rw [Form.mulZ,rescale_coord,a p,mul_assoc]

theorem Good.minus (a : Good xs d f u) (b : Good xs d g v) :
    Good xs d (minus f g) (u-v) := by
  simpa [Form.minus,sub_eq_add_neg] using a.plus (b.mulZ (-1))

theorem X_good (xs : List ℝ) (j : ℕ) : Good xs 1 (X j) (var xs j) := by
  intro p t
  rw [X,coord]

theorem slab_good (k : ℤ) (len : xs.length = 6) : Good xs 1 (slab k) k := by
  have h : var xs 6 = 1 := by
    simp [var,List.getElem?_eq_none (by omega : xs.length ≤ 6)]
  simpa [slab,h] using (X_good xs 6).mulZ k

theorem nil_good (xs : List ℝ) (d : ℕ) : Good xs d nil 0 := by
  intro p t
  generalize t+d=a
  cases a <;> simp [nil,coord]

theorem id_good (xs : List ℝ) : Good xs 0 id 1 := by
  intro p t
  simp

theorem Good.run (h : Good xs k f v) : (run f).coord xs 0 k = v := by
  simpa [Form.run,coord] using (h (.term 0 1) 0)

#print axioms Good.run
#print axioms Good.times
end Form
end D4.Seed
