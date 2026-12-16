import SpinCross
import SpinData

/-!
# Restoring norms in the six-variable numerator

Before making the four linear substitutions, retain the products of
column lengths in two variables u,v. Transposing the two pairs exchanges
u with v and the two off-diagonal cross entries. The table itself needs
only the lower triangle.
-/

namespace D4.Six

def normFactor (X : Poly) (p q : ℕ) :=
  mul (pow (scale 2 (plus one X)) p) (pow (scale 2 (plus one (scale (-1) X))) q)

def liftTerm (l m i j : ℕ) (k : Spin.Sparse.Item) : Poly :=
  let e := k.1
  let p := (l-i-(e.a+e.c))/2
  let q := (m+i-(e.b+e.d))/2
  let r := (l-j-(e.a+e.b))/2
  let t := (m+j-(e.c+e.d))/2
  bump ⟨0,0,e.a,e.b,e.c,e.d⟩ (scale k.2 (mul (normFactor X0 p q) (normFactor X1 r t)))

def liftRow (src : Spin.Sparse.Raw) (l m i j : ℕ) : Poly :=
  addAll ((src l m i j).map (liftTerm l m i j))

def exchange (e : Exp) : Exp := ⟨e.v,e.u,e.a,e.c,e.b,e.d⟩

def rawEntry (src : Spin.Sparse.Raw) (s m : ℕ) (i j : Fin (s+1)) : Poly :=
  if j ≤ i then liftRow src (m+s) m i.val j.val
  else sort (relabel exchange (liftRow src (m+s) m j.val i.val))

def entries (src : Spin.Sparse.Raw) (s m : ℕ) :=
  Vector.ofFn fun i : Fin (s+1) => Vector.ofFn fun j : Fin (s+1) => rawEntry src s m i j

noncomputable section
variable (u v a b c d : ℝ)

theorem eval_normFactor (X : Poly) (p q : ℕ) :
    eval u v a b c d (normFactor X p q) =
    (2*(1+eval u v a b c d X))^p * (2*(1-eval u v a b c d X))^q := by
  simp [normFactor,eval_prod,eval_pow,eval_num,eval_add,eval_one,sub_eq_add_neg]

theorem eval_liftTerm (D l m i j : ℕ) (k : Spin.Sparse.Item) :
    eval u v a b c d (liftTerm l m i j k) / D =
      (Spin.Sparse.translate D l m i j k).restore a b c d
        (2*(1+u)) (2*(1-u)) (2*(1+v)) (2*(1-v)) := by
  simp only [liftTerm,eval_bump,eval_num,eval_prod,eval_normFactor,eval_X0,eval_X1,
    mono,pow_zero,Spin.Term.restore,Spin.Term.top,Spin.Sparse.translate]
  ring

theorem eval_liftRow (src : Spin.Sparse.Raw) (D l m i j : ℕ) :
    eval u v a b c d (liftRow src l m i j) / D =
      Spin.restore (Spin.Sparse.decoded D src l m i j) a b c d
        (2*(1+u)) (2*(1-u)) (2*(1+v)) (2*(1-v)) := by
  rw [liftRow,eval_all,Spin.restore,Spin.Sparse.decoded]
  generalize src l m i j = q
  induction q with
  | nil => simp
  | cons x q ih =>
    simp only [List.map_cons,List.sum_cons,add_div,eval_liftTerm,ih]

theorem eval_exchange (p : Poly) :
    eval u v a b c d (sort (relabel exchange p)) = eval v u a c b d p := by
  rw [eval,eval_sort]
  apply apply_relabel
  intro e
  simp only [mono,exchange]
  ring

theorem eval_entry (src : Spin.Sparse.Raw) (D s m : ℕ) (i j : Fin (s+1)) :
    eval u v (a+b+c+d) (a+b-c-d) (a-b+c-d) (a-b-c+d)
      (entries src s m)[i.val][j.val] / D =
        Spin.entry (Spin.Sparse.decoded D src) m i j u v a b c d := by
  simp only [entries,Vector.getElem_ofFn,rawEntry,Spin.entry]
  split
  · rw [eval_liftRow,Spin.crossed]
  · rw [eval_exchange,eval_liftRow,Spin.crossed]
    congr 1 <;> ring

#print axioms eval_liftRow
#print axioms eval_exchange
#print axioms eval_entry
end
end D4.Six
