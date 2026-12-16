import SpinSix

/-!
# Fused sums and products of sparse polynomials

Each bucket is a list. The full exponent tuple is compared, so the
modulus need not be injective, prime, or a degree bound. Empty arrays
fall back to creating a bucket. Sorting may be done once at the end.
-/

namespace D4.Six.Buckets

abbrev Store := Array Poly

def start (n : ℕ) : Store := Array.replicate n []

def finish (s : Store) : Poly := s.toList.flatten

def insert (u : Item) : Poly → Poly
  | [] => [u]
  | v::p => if u.1 = v.1 then (v.1,u.2+v.2)::p else v::insert u p

def deposit (s : Store) (u : Item) : Store :=
  let i := u.1.key % s.size
  if i < s.size then s.modify i (insert u) else s.push [u]

def addMul (s : Store) (k : ℤ) (e : Exp) (p : Poly) : Store :=
  if k=0 then s else p.foldl (fun a t => deposit a (e.plus t.1,k*t.2)) s

def product (s : Store) (p q : Poly) : Store :=
  p.foldl (fun a t => addMul a t.2 t.1 q) s

def times (n : ℕ) (p q : Poly) := sort (finish (product (start n) p q))

noncomputable section

variable (f : Exp → ℝ)

theorem apply_insert (u : Item) (p : Poly) : apply f (insert u p) = u.2*f u.1 + apply f p := by
  induction p with
  | nil => rw [insert,head]
  | cons v p ih =>
    rw [insert]
    split
    · rename_i h
      rw [head,head]
      simp only [h,Int.cast_add]
      ring
    · rw [head,ih,head]
      ring

theorem apply_append (p q : Poly) : apply f (p++q) = apply f p + apply f q := by
  simp [apply]

theorem apply_modify (u : Item) (xs : List Poly) (i : ℕ) (h : i < xs.length) :
    apply f ((xs.modify i (insert u)).flatten) = u.2*f u.1 + apply f xs.flatten := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.modify_zero_cons,List.flatten_cons,List.flatten_cons,apply_append,
        apply_append,apply_insert,add_assoc]
    | succ i =>
      rw [List.modify_succ_cons,List.flatten_cons,List.flatten_cons,apply_append,
        apply_append,ih i (by simpa using h)]
      ring

theorem apply_deposit (s : Store) (u : Item) :
    apply f (finish (deposit s u)) = u.2*f u.1 + apply f (finish s) := by
  unfold deposit finish
  dsimp only
  split
  · rename_i h
    rw [Array.toList_modify]
    exact apply_modify _ _ _ _ (by simpa using h)
  · rw [Array.toList_push,List.flatten_append,apply_append]
    simp [head,empty,add_comm]

theorem apply_start (n : ℕ) : apply f (finish (start n)) = 0 := by
  rw [start,finish,Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,List.nil_append,ih]

variable (u v a b c d : ℝ)

theorem eval_addMul (s : Store) (k : ℤ) (e : Exp) (p : Poly) :
    eval u v a b c d (finish (addMul s k e p)) =
    eval u v a b c d (finish s) + k * mono u v a b c d e * eval u v a b c d p := by
  unfold addMul
  split
  · rename_i h
    simp [h]
  · induction p generalizing s with
    | nil => simp [eval_zero]
    | cons t p ih =>
      rw [List.foldl_cons,ih,eval_cons]
      unfold eval
      rw [apply_deposit]
      simp only [mono_plus,Int.cast_mul]
      ring

theorem eval_product (s : Store) (p q : Poly) :
    eval u v a b c d (finish (product s p q)) =
    eval u v a b c d (finish s) + eval u v a b c d p * eval u v a b c d q := by
  unfold product
  induction p generalizing s with
  | nil => simp [eval_zero]
  | cons t p ih =>
    rw [List.foldl_cons,ih,eval_addMul,eval_cons]
    ring

theorem eval_times (n : ℕ) (p q : Poly) :
    eval u v a b c d (times n p q) = eval u v a b c d p * eval u v a b c d q := by
  rw [times,eval,eval_sort]
  exact (eval_product _ _ _ _ _ _ _ _ _).trans (by rw [eval,apply_start,zero_add])

#print axioms eval_addMul
#print axioms eval_product
#print axioms eval_times
end
end D4.Six.Buckets
