import PaymentWeights
import PaymentContract

namespace D4.Seed.Form
open D4.Physical Six Six.Frac

variable {xs : List ℝ} {x y z u v w t : ℝ}
  {c d r m : ℕ} {l : ℤ}

theorem elem_good {ps : List Op} {vs : List ℝ} {k : ℕ} {h : ℝ}
    (ok : List.Forall₂ (fun p v => Good xs k p (h*v)) ps vs) (i : ℕ) :
    Good xs (k*i) (elem ps i) (h^i * elementary vs i) := by
  induction ok generalizing i with
  | nil =>
    cases i
    · simpa [elem,elementary] using id_good xs
    · simp only [elem,elementary,Nat.succ_ne_zero,↓reduceIte,mul_zero]
      exact nil_good _ _
  | cons hhead _ ih =>
    cases i with
    | zero => simpa [elem,elementary] using id_good xs
    | succ i =>
      have h := hhead.times (ih i)
      rw [Nat.add_comm k,←Nat.mul_succ] at h
      rw [elem,elementary]
      convert (ih (i+1)).plus h using 1
      ring

theorem linear_good {j : ℕ} (len : xs.length = 6)
    (eq : (m:ℝ) * var xs j - l = r*x) :
    Good xs 1 (linear l m j) (r*x) := by
  rw [←eq,linear]
  split
  · rename_i h
    simp only [h,Int.cast_zero,sub_zero]
    simpa using (X_good xs j).mulZ m
  · simpa using ((X_good xs j).mulZ m).minus (slab_good l len)

def RepresentsInputs (l : ℤ) (r m : ℕ) (xs : List ℝ)
    (x y z u v w : ℝ) : Prop :=
  xs.length = 6 ∧
  (m:ℝ) * var xs 0 - l = r*x ∧ (m:ℝ) * var xs 1 - l = r*y ∧
  (m:ℝ) * var xs 2 - l = r*z ∧ (m:ℝ) * var xs 3 - l = r*u ∧
  (m:ℝ) * var xs 4 - l = r*v ∧ (m:ℝ) * var xs 5 - l = r*w

theorem physical (x y z u v w : ℝ) :
    RepresentsInputs 0 1 1 [x,y,z,u,v,w] x y z u v w := by
  simp [RepresentsInputs,var]

noncomputable def image (l : ℤ) (r m : ℕ) (x : ℝ) : ℝ := (l+r*x)/m

theorem transformed (l : ℤ) (r : ℕ) (hm : 0 < m) (x y z u v w : ℝ) :
    RepresentsInputs l r m ([x,y,z,u,v,w].map (image l r m)) x y z u v w := by
  have h (a : ℝ) : (m:ℝ) * image l r m a - l = r*a := by
    unfold image
    rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    ring
  simp [RepresentsInputs,var,h]

set_option maxHeartbeats 1600000 in
theorem weight_good (A : RepresentsInputs l r m xs x y z u v w) (hd : 0 < d)
    (g : S4.Kind) :
    Good xs (degree g) (weight c d l r m g)
      ((denominator d r g:ℝ) * atR x y z u v w (g.weight c d)) := by
  rcases A with ⟨hl,h₀,h₁,h₂,h₃,h₄,h₅⟩
  have R : Good xs 1 (slab r) r := by simpa using slab_good r hl
  have a := linear_good hl h₀
  have b := linear_good hl h₁
  have t := linear_good hl h₂
  have e := linear_good hl h₃
  have f := linear_good hl h₄
  have s := linear_good hl h₅
  cases g with
  | one =>
    simpa [degree,weight,denominator,S4.Kind.weight,Frac.num_eq] using id_good xs
  | det4 =>
    rw [S4.det_eq,denominator,Nat.cast_pow]
    exact R.determinant a b t e f s
  | es j =>
    rw [S4.es_eq _ _ _ _ _ _ hd,denominator,Nat.cast_pow]
    exact elem_good (h:=((d*r^2:ℕ):ℝ)) (k:=2)
      (.cons (R.edge_bound hd a) (.cons (R.edge_bound hd b)
       (.cons (R.edge_bound hd t) (.cons (R.edge_bound hd e)
       (.cons (R.edge_bound hd f) (.cons (R.edge_bound hd s) .nil)))))) j
  | em j =>
    rw [S4.em_eq,denominator,Nat.cast_pow,Nat.cast_pow]
    exact elem_good (h:=((r:ℝ)^3)) (k:=3)
      (.cons (R.triangle a b e) (.cons (R.triangle a t f)
       (.cons (R.triangle b t s) (.cons (R.triangle e f s) .nil)))) j

#print axioms weight_good
end D4.Seed.Form
