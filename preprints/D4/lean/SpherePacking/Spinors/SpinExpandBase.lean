import SpinLift
import CountCompact

/-!
# Exact six-coordinate expansion of a packed spinor bank

The ordinary pair and mixed singleton expressions use the same
coefficient map. Extra powers of the Gram denominator appear exactly
for the selected singleton columns. A repeated site introduces no
division by a column length, even at the diagonal.
-/

namespace D4.Kernel
open Six Finset

def isLast (r : Packed.Spin) (i : ℕ) : Bool := r.extra && decide (i+1 = r.mat.n)

def col (r : Packed.Spin) (i : ℕ) : Fin (r.s+1) :=
  ⟨(if isLast r i then 0 else r.m%2+2*(i%r.count))%(r.s+1), Nat.mod_lt _ (by omega)⟩

def price (r : Packed.Spin) (p : Bool) (i : ℕ) : ℤ :=
  if isLast r i then (if p then r.amp else 0) else (if p then 0 else 1)

def index (r : Packed.Spin) (p : Bool) (i : ℕ) : ℕ :=
  if p then 0 else i/r.count

def rawTerm (r : Packed.Spin) (p q : Bool)
    (M : Array ℤ) (w : Vector (Vector Poly (r.s+1)) (r.s+1)) (i j : ℕ) : Poly :=
  bump ⟨index r p i,index r q j,0,0,0,0⟩
    (scale (Table.get M i j * price r p i * price r q j)
      w[(col r i).val][(col r j).val])

def rawGrid (src : Spin.Sparse.Raw) (r : Packed.Spin) (p q : Bool) : Poly :=
  let w := entries src r.s r.m
  let M := Packed.values r.mat.g
  let cols := List.range r.mat.n
  addAll (cols.map fun i => addAll (cols.map (rawTerm r p q M w i)))

def rawPart (src : Spin.Sparse.Raw) (r : Packed.Spin) (p q : Bool) : Poly :=
  if (p || q) && !r.extra then [] else rawGrid src r p q

def expandFrom (src : Spin.Sparse.Raw) (L : List Packed.Spin) (p q : Bool) : Poly :=
  cross (addAll (L.map fun r => rawPart src r p q))

noncomputable section

variable (u v a b c d : ℝ) (D : ℕ) (src : Spin.Sparse.Raw)

def denominator (D : ℕ) (p q : Bool) : ℝ := D * Block.den ^ (1 + p.toNat + q.toNat)

theorem price_eq (r : Packed.Spin) (p : Bool) (i : ℕ) :
    (price r p i:ℝ) * u^index r p i / Block.den^p.toNat = r.part.power i p u := by
  rw [Part.power, show r.part.last i = isLast r i from rfl]
  cases p <;> cases h : isLast r i <;> simp [price,index,Packed.Spin.part,h]

theorem rawTerm_eq (r : Packed.Spin) (p q : Bool) (i j : ℕ) :
    eval u v (a+b+c+d) (a+b-c-d) (a-b+c-d) (a-b-c+d)
      (rawTerm r p q (Packed.values r.mat.g) (entries src r.s r.m) i j) / denominator D p q =
    Table.value Block.den r.part.g i j * (r.part.power i p u * r.part.power j q v *
      Spin.entry (Spin.Sparse.decoded D src) r.part.m
        (r.part.column i) (r.part.column j) u v a b c d) := by
  change _ = Table.value Block.den (Packed.values r.mat.g) i j *
    (r.part.power i p u * r.part.power j q v *
      Spin.entry (Spin.Sparse.decoded D src) r.m (col r i) (col r j) u v a b c d)
  rw [rawTerm,eval_bump,eval_num,Table.value,← price_eq,← price_eq,
    ← eval_entry,denominator,pow_add,pow_add,pow_one]
  simp only [mono,pow_zero,Int.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem eval_range (n : ℕ) (f : ℕ → Poly) (z : ℝ) :
    eval u v a b c d (addAll ((List.range n).map f)) / z =
      ∑ i ∈ range n, eval u v a b c d (f i) / z := by
  rw [eval_all]
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_div,ih,sum_range_succ]

theorem rawGrid_eq (r : Packed.Spin) (p q : Bool) :
    eval u v (a+b+c+d) (a+b-c-d) (a-b+c-d) (a-b-c+d)
      (rawGrid src r p q) / denominator D p q =
      r.part.eval (Spin.Sparse.decoded D src) p q u v a b c d := by
  rw [rawGrid,Part.eval]
  simp only [eval_range,rawTerm_eq]
  rfl

theorem rawPart_eq (r : Packed.Spin) (p q : Bool) :
    eval u v (a+b+c+d) (a+b-c-d) (a-b+c-d) (a-b-c+d)
      (rawPart src r p q) / denominator D p q =
      r.part.eval (Spin.Sparse.decoded D src) p q u v a b c d := by
  rw [rawPart]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    rcases h with ⟨hp|hq,extra⟩
    · simp [eval_zero,Part.eval,Part.power,Part.last,Packed.Spin.part,hp,extra]
    · simp [eval_zero,Part.eval,Part.power,Part.last,Packed.Spin.part,hq,extra]
  · exact rawGrid_eq _ _ _ _ _ _ _ _ _ _ _

theorem expandFrom_eq (L : List Packed.Spin) (p q : Bool) :
    eval u v a b c d (expandFrom src L p q) / denominator D p q =
      value (L.map Packed.Spin.part) (Spin.Sparse.decoded D src) p q u v a b c d := by
  rw [expandFrom,eval_cross,eval_all,value]
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons,List.sum_cons,add_div,rawPart_eq,ih]


#print axioms rawTerm_eq
#print axioms rawGrid_eq
end
end D4.Kernel
