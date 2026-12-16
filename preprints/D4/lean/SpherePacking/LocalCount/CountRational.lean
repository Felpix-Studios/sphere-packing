import SpinHorner

/-! Integer sparse arithmetic with a common strictly positive denominator.
    The executable operations are separate from their real semantics. -/
namespace D4.Six
open Finset

structure Frac where
  p : Poly
  d : ℕ
  pos : 0 < d

namespace Frac

def ofInt (p : Poly) : Frac := ⟨p,1,by decide⟩

def const (k : ℤ) (d : ℕ := 1) : Frac :=
  ⟨scale k one, max d 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩

def times (k : ℤ) (a : Frac) : Frac := ⟨scale k a.p,a.d,a.pos⟩

def divide (a : Frac) (k : ℕ) : Frac :=
  ⟨a.p,a.d*max k 1,Nat.mul_pos a.pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩

def add (x y : Frac) : Frac :=
  let d := Nat.lcm x.d y.d
  ⟨plus (scale ↑(d/x.d) x.p) (scale ↑(d/y.d) y.p),d,Nat.lcm_pos x.pos y.pos⟩

def sub (x y : Frac) : Frac := add x (times (-1) y)

def prod (x y : Frac) : Frac := ⟨mul x.p y.p,x.d*y.d,Nat.mul_pos x.pos y.pos⟩

def power (x : Frac) (n : ℕ) : Frac := ⟨pow x.p n,x.d^n,pow_pos x.pos n⟩

instance : Add Frac := ⟨add⟩
instance : Sub Frac := ⟨sub⟩
instance : Mul Frac := ⟨prod⟩
instance : Neg Frac := ⟨times (-1)⟩
instance : Pow Frac ℕ := ⟨power⟩
instance (n : ℕ) : OfNat Frac n := ⟨const n⟩

def combineList : ℕ → List Frac → Frac
  | 0, xs => xs.foldl add 0
  | _+1, [] => 0
  | _+1, [p] => p
  | n+1, p::q::xs =>
    let ys := p::q::xs
    let k := ys.length / 2
    add (combineList n (ys.take k)) (combineList n (ys.drop k))

def many (xs : List Frac) := combineList 20 xs

def total (n : ℕ) (f : ℕ → Frac) := many ((List.range n).map f)

def transform (r : Exp → Exp) (p : Frac) : Frac := ⟨sort (relabel r p.p),p.d,p.pos⟩

noncomputable section
variable (u v a b c d : ℝ)

def atR (p : Frac) := eval u v a b c d p.p / p.d

theorem ofInt_eq (p : Poly) : atR u v a b c d (ofInt p) = eval u v a b c d p := by
  simp [atR,ofInt]

theorem const_eq (k : ℤ) (m : ℕ) (h : 0 < m) :
    atR u v a b c d (const k m) = (k:ℝ)/m := by
  simp [atR,const,eval_num,eval_one,max_eq_left (Nat.succ_le_of_lt h)]

theorem num_eq (n : ℕ) : atR u v a b c d (no_index (OfNat.ofNat n)) = (n:ℝ) := by
  change atR _ _ _ _ _ _ (const n 1) = _
  simp [const_eq _ _ _ _ _ _ _ _ Nat.zero_lt_one]

theorem times_eq (k : ℤ) (x : Frac) :
    atR u v a b c d (times k x) = (k:ℝ) * atR u v a b c d x := by
  simp [atR,times,eval_num,mul_div_assoc]

theorem divide_eq (x : Frac) {k : ℕ} (h : 0 < k) :
    atR u v a b c d (x.divide k) = atR u v a b c d x / k := by
  simp [atR,divide,max_eq_left (Nat.succ_le_of_lt h),div_div]

lemma commonDen (A : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (g : m ∣ n) :
    ((↑(n/m):ℝ) * A) / n = A / m := by
  have h : (↑(n/m):ℝ) * m = n := by exact_mod_cast Nat.div_mul_cancel g
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination A * h

theorem add_eq (x y : Frac) :
    atR u v a b c d (x+y) = atR u v a b c d x + atR u v a b c d y := by
  change atR _ _ _ _ _ _ (add x y) = _
  simp only [atR,add,eval_add,eval_num,Int.cast_natCast,add_div]
  rw [commonDen _ x.pos (Nat.lcm_pos x.pos y.pos) (Nat.dvd_lcm_left _ _),
    commonDen _ y.pos (Nat.lcm_pos x.pos y.pos) (Nat.dvd_lcm_right _ _)]

theorem sub_eq (x y : Frac) :
    atR u v a b c d (x-y) = atR u v a b c d x - atR u v a b c d y := by
  change atR _ _ _ _ _ _ (x + times (-1) y) = _
  simp [add_eq,times_eq,sub_eq_add_neg]

theorem mul_eq (x y : Frac) :
    atR u v a b c d (x*y) = atR u v a b c d x * atR u v a b c d y := by
  change atR _ _ _ _ _ _ (prod x y) = _
  simp [atR,prod,eval_prod,div_mul_div_comm]

theorem power_eq (x : Frac) (n : ℕ) :
    atR u v a b c d (x^n) = atR u v a b c d x ^ n := by
  change atR _ _ _ _ _ _ (power x n) = _
  simp [atR,power,eval_pow,div_pow]

theorem list_eq (n : ℕ) (ps : List Frac) :
    atR u v a b c d (combineList n ps) = (ps.map (atR u v a b c d)).sum := by
  induction n generalizing ps with
  | zero =>
    have loop (s : Frac) : atR u v a b c d (ps.foldl add s) =
        atR u v a b c d s + (ps.map (atR u v a b c d)).sum := by
      induction ps generalizing s with
      | nil => simp
      | cons p ps ih =>
        rw [List.foldl_cons,ih,show add s p = s+p from rfl,add_eq,List.map_cons,List.sum_cons,add_assoc]
    rw [combineList,loop,num_eq]
    simp
  | succ n ih =>
    match ps with
    | [] => simp [combineList,num_eq]
    | [p] => simp [combineList]
    | p::q::ps =>
      rw [combineList]
      change atR _ _ _ _ _ _ (combineList n _ + combineList n _) = _
      rw [add_eq,ih,ih,← List.sum_append,← List.map_append,List.take_append_drop]

theorem many_eq (ps : List Frac) :
    atR u v a b c d (many ps) = (ps.map (atR u v a b c d)).sum :=
  list_eq _ _ _ _ _ _ _ _

theorem total_eq (n : ℕ) (f : ℕ → Frac) :
    atR u v a b c d (total n f) = ∑ i ∈ range n, atR u v a b c d (f i) := by
  rw [total,many_eq]
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,ih,sum_range_succ]

theorem transform_eq (u' v' a' b' c' d' : ℝ) (r : Exp → Exp)
    (h : ∀ e, mono u v a b c d (r e) = mono u' v' a' b' c' d' e) (p : Frac) :
    atR u v a b c d (transform r p) = atR u' v' a' b' c' d' p := by
  simp only [atR,transform,eval,eval_sort]
  rw [apply_relabel _ _ _ h]

#print axioms add_eq
#print axioms mul_eq
#print axioms total_eq
#print axioms transform_eq
end
end Frac
end D4.Six
