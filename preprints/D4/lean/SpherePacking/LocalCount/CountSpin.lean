import SpinTable
import CountBlock

/-! Payload spinor blocks use power-major order. Each ordinary column
    has k = m mod 2 + 2*(i mod count) and power i/count. The last column
    of an augmented block represents an omitted singleton. -/
noncomputable section
namespace D4
namespace Kernel
open Finset

structure Part where
  m : ℕ
  s : ℕ
  n : ℕ
  count : ℕ
  extra : Bool
  amp : ℝ
  g : Array ℤ

def Part.last (r : Part) (i : ℕ) := r.extra && decide (i+1 = r.n)

def Part.column (r : Part) (i : ℕ) : Fin (r.s+1) :=
  ⟨(if r.last i then 0 else r.m%2 + 2*(i%r.count))%(r.s+1),Nat.mod_lt _ (by omega)⟩

def Part.power (r : Part) (i : ℕ) (single : Bool) (x : ℝ) :=
  if r.last i then (if single then r.amp else 0)
  else if single then 0 else x^(i/r.count)

def Part.valid (r : Part) : Prop :=
  2*r.m+r.s ≤ 14 ∧ (∀ i ∈ range r.n, Even (r.m + (r.column i).val)) ∧
  Zonal.PSD (range r.n) (Table.value Block.den r.g)

def Part.parity (r : Part) :=
  decide (2*r.m+r.s ≤ 14) && (List.range r.n).all (fun i => decide ((r.m+(r.column i).val)%2 = 0))

theorem Part.make {r : Part} (h : r.parity = true)
    (z : Zonal.PSD (range r.n) (Table.value Block.den r.g)) : r.valid := by
  simp only [parity,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun i hi => Nat.even_iff.mpr (h.2 i (List.mem_range.mpr (mem_range.mp hi))),z⟩

def Part.eval (r : Part) (P : Spin.Table) (sing₁ sing₂ : Bool) (u v a b c d : ℝ) :=
  ∑ i ∈ range r.n, ∑ j ∈ range r.n,
    Table.value Block.den r.g i j * (r.power i sing₁ u * r.power j sing₂ v *
      Spin.entry P r.m (r.column i) (r.column j) u v a b c d)

abbrev Bank := List Part
def valid (L : Bank) := ∀ r ∈ L, r.valid

def value (L : Bank) (P : Spin.Table) (sing₁ sing₂ : Bool) (u v a b c d : ℝ) :=
  (L.map fun r => r.eval P sing₁ sing₂ u v a b c d).sum

theorem validNil : valid [] := by simp [valid]

theorem cons {r : Part} {L : Bank} (h : r.valid) (v : valid L) : valid (r::L) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq|s
  · exact eq.symm ▸ h
  · exact v x s

variable {ι κ : Type*} {S : Finset ι} {U : Finset κ} {P : Spin.Table}
  {t : κ → κ → ℝ} {a b : ι → κ} {L : Bank}

def Part.model (r : Part) (t : κ → κ → ℝ) (a b : ι → κ) (single : ι → Bool) :
    Spin.Block ι ℕ where
  m := r.m
  s := r.s
  J := range r.n
  M := Table.value Block.den r.g
  k _ := r.column
  w x i := r.power i (single x) (t (a x) (b x))

def contract (L : Bank) (P : Spin.Table) (t : κ → κ → ℝ) (a b : ι → κ)
    (single : ι → Bool) (x y : ι) :=
  value L P (single x) (single y) (t (a x) (b x)) (t (a y) (b y))
    (t (a x) (a y)) (t (a x) (b y)) (t (b x) (a y)) (t (b x) (b y))

theorem positive (h : valid L) (pass : Spin.Table.Pass P 14)
    (phys : Physical.Realized U t) (left : ∀ i ∈ S, a i ∈ U) (right : ∀ i ∈ S, b i ∈ U)
    (single : ι → Bool) : Zonal.PSD S (contract L P t a b single) := by
  induction L with
  | nil =>
    intro w
    simp [contract,value]
  | cons r L ih =>
    obtain ⟨bound,ev,psd⟩ := h r (by simp)
    have v : (r.model t a b single).Range S 14 := ⟨bound,fun _ _ => ev⟩
    have z := Spin.tableBlock_pos pass v psd phys left right
    exact z.add (ih (fun i hi => h i (by simp [hi])))

#print axioms Part.make
#print axioms validNil
#print axioms cons
#print axioms positive
end Kernel
end D4
