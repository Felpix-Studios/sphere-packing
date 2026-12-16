import CreditCodeOps
import SpinLiteral
import SpinFold

/-! Read the six-variable spin table directly from the packed input.
The projectors retain exactly the exponents needed by the four small
contractions. Change their variable order only after checking the sum. -/
namespace D4.Credit.Triple
open Kernel Kernel.SpinLiteral

def Degree.dilate (a : Degree) (n : Nat) : Degree :=
  ⟨Nat.mul a.x n, Nat.mul a.y n, Nat.mul a.z n⟩

def Degree.subst (a b c d : Degree) :=
  ((a.dilate d.x).add (b.dilate d.y)).add (c.dilate d.z)

def changeOne (w f : Nat) (a b c : Degree) (t : Nat) : Code :=
  let k := Nat.mod t 1073741824
  let d := Degree.subst a b c ⟨k/33554432,k/1048576%32,k/32768%32⟩
  let v := Nat.mod (Nat.shiftRight t 30) (Nat.shiftLeft 1 f)
  Code.mono w d (Int.sub (Int.ofNat v) (Int.ofNat (Nat.shiftLeft 1 (f-1))))

def changePart (w f : Nat) (a b c : Degree) : Nat → Nat → Code
  | 0, _ => Code.zero
  | i+1, t =>
    if Nat.beq t 0 then Code.zero
    else (changeOne w f a b c t).plusCode
      (changePart w f a b c i (Nat.shiftRight t (Nat.add f 30)))

def changeScan (w f : Nat) (a b c : Degree) : List Nat → Code
  | [] => Code.zero
  | t::ts => (changePart w f a b c 32 t).plusCode (changeScan w f a b c ts)

noncomputable section

def project (s : Shape) (x y z : ℝ) (p : Six.Exp) : ℝ :=
  Degree.value x y z (s.project p.u p.v p.a p.b p.c p.d)

lemma part_ok (s : Shape) (w f : ℕ) (x y z : ℝ) (n t : ℕ) :
    Good w x y z (part s w f n t)
      (Six.apply (project s x y z) (SpinLiteral.segment f n t)) := by
  induction n generalizing t with
  | zero => exact Good.zero
  | succ n ih =>
    rw [part,SpinLiteral.segment]
    split
    · exact Good.zero
    · rw [Six.head]
      exact (Good.mono
        (s.project (entry f t).1.u (entry f t).1.v (entry f t).1.a
          (entry f t).1.b (entry f t).1.c (entry f t).1.d) (entry f t).2).add (ih _)

lemma decoded_cons (s : Shape) (f : ℕ) (x y z : ℝ) (t : ℕ) (ts : List ℕ) :
    Six.apply (project s x y z) (decode f (t::ts)) =
      Six.apply (project s x y z) (SpinLiteral.segment f 32 t) +
      Six.apply (project s x y z) (decode f ts) := by
  simp only [Six.apply,decode,List.flatMap_cons,List.map_append,List.sum_append]

theorem scan_ok (s : Shape) (w f : ℕ) (x y z : ℝ) (ts : List ℕ) :
    Good w x y z (scan s w f ts) (Six.apply (project s x y z) (decode f ts)) := by
  induction ts with
  | nil => exact Good.zero
  | cons t ts ih =>
    rw [scan,decoded_cons]
    exact (part_ok _ _ _ _ _ _ _ _).add ih

lemma Degree.value_dilate (a : Degree) (x y z : ℝ) (n : Nat) :
    Degree.value x y z (a.dilate n) = Degree.value x y z a ^ n := by
  change x^(a.x*n) * y^(a.y*n) * z^(a.z*n) = _
  simp only [Degree.value,pow_mul,mul_pow]

lemma Degree.value_subst (a b c d : Degree) (x y z : ℝ) :
    Degree.value x y z (Degree.subst a b c d) =
      Degree.value (Degree.value x y z a) (Degree.value x y z b) (Degree.value x y z c) d := by
  rw [Degree.subst,Degree.value_add,Degree.value_add,Degree.value_dilate,
    Degree.value_dilate,Degree.value_dilate]
  rfl

lemma changePart_ok (w f : ℕ) (a b c : Degree) (x y z : ℝ) (n t : ℕ) :
    Good w x y z (changePart w f a b c n t)
      (Six.apply (project .plain (Degree.value x y z a)
        (Degree.value x y z b) (Degree.value x y z c)) (SpinLiteral.segment f n t)) := by
  induction n generalizing t with
  | zero => exact Good.zero
  | succ n ih =>
    rw [changePart,SpinLiteral.segment]
    split
    · exact Good.zero
    · rw [Six.head]
      apply Good.add _ (ih _)
      unfold project
      rw [← Degree.value_subst]
      exact Good.mono (Degree.subst a b c
        ⟨(entry f t).1.u,(entry f t).1.v,(entry f t).1.a⟩) (entry f t).2

theorem changeScan_ok (w f : ℕ) (a b c : Degree) (x y z : ℝ) (ts : List ℕ) :
    Good w x y z (changeScan w f a b c ts)
      (Six.apply (project .plain (Degree.value x y z a)
        (Degree.value x y z b) (Degree.value x y z c)) (decode f ts)) := by
  induction ts with
  | nil => exact Good.zero
  | cons t ts ih =>
    rw [changeScan,decoded_cons]
    exact (changePart_ok _ _ _ _ _ _ _ _ _ _).add ih

def Correct (s : Shape) (p q : Six.Poly) : Prop :=
  ∀ x y z, Six.apply (project s x y z) p = Six.apply (project .plain x y z) q

theorem correct {s : Shape} {w f g : ℕ} {p q : List ℕ}
    (h : Code.same w (scan s w f p) (scan .plain w g q) = true) :
    Correct s (decode f p) (decode g q) := by
  intro x y z
  exact (scan_ok _ _ _ _ _ _ _).unique (scan_ok _ _ _ _ _ _ _) h

variable {p : Six.Poly} {q : List ℕ} {g : ℕ}

theorem diagonal_ok (h : Correct .diagonal p (decode g q))
    (w : ℕ) (a b c : Degree) (x y z d e f : ℝ) :
    Good w x y z (changeScan w g a b c q)
      (Six.eval (Degree.value x y z a) (Degree.value x y z b) (Degree.value x y z c)
        d e f (Kernel.Fold.k2 p)) := by
  rw [Kernel.Fold.k2,Kernel.Fold.permute,Six.eval,Six.eval_sort,
    Six.apply_relabel _ (project .diagonal (Degree.value x y z a)
      (Degree.value x y z b) (Degree.value x y z c)) _ _ p,h]
  · exact changeScan_ok _ _ _ _ _ _ _ _ _
  · intro i
    simp [Six.mono,project,Degree.value,Shape.project,Nat.add_eq]

theorem common_ok (h : Correct .common p (decode g q))
    (w : ℕ) (a b c : Degree) (x y z d e f : ℝ) :
    Good w x y z ((Code.mono w ⟨0,0,0⟩ 2).times (changeScan w g a b c q))
      (Six.eval (Degree.value x y z a) (Degree.value x y z b) (Degree.value x y z c)
        d e f (Kernel.Fold.k3 p)) := by
  rw [Kernel.Fold.k3,Six.eval_num,Kernel.Fold.permute,Six.eval,Six.eval_sort,
    Six.apply_relabel _ (project .common (Degree.value x y z a)
      (Degree.value x y z b) (Degree.value x y z c)) _ _ p,h]
  · exact (Good.const _).mul (changeScan_ok _ _ _ _ _ _ _ _ _)
  · intro i
    simp [Six.mono,project,Degree.value,Shape.project,Nat.add_eq]

theorem mixed_ok (h : Correct .mixed p (decode g q))
    (w : ℕ) (a b c : Degree) (x y z d e f : ℝ) :
    Good w x y z ((Code.mono w ⟨0,0,0⟩ 2).times (changeScan w g b c a q))
      (Six.eval (Degree.value x y z a) (Degree.value x y z b) (Degree.value x y z c)
        d e f (Kernel.Fold.mixed p)) := by
  rw [Kernel.Fold.mixed,Six.eval_num,Kernel.Fold.permute,Six.eval,Six.eval_sort,
    Six.apply_relabel _ (project .mixed (Degree.value x y z b)
      (Degree.value x y z c) (Degree.value x y z a)) _ _ p,h]
  · exact (Good.const _).mul (changeScan_ok _ _ _ _ _ _ _ _ _)
  · intro i
    simp [Six.mono,project,Degree.value,Shape.project,Nat.add_eq]
    ring

theorem single_ok (h : Correct .single p (decode g q))
    (w : ℕ) (a b c : Degree) (x y z d e f : ℝ) :
    Good w x y z (changeScan w g a b c q)
      (Six.eval (Degree.value x y z a) (Degree.value x y z b) (Degree.value x y z c)
        d e f (Kernel.Fold.single p)) := by
  rw [Kernel.Fold.single,Kernel.Fold.permute,Six.eval,Six.eval_sort,
    Six.apply_relabel _ (project .single (Degree.value x y z a)
      (Degree.value x y z b) (Degree.value x y z c)) _ _ p,h]
  · exact changeScan_ok _ _ _ _ _ _ _ _ _
  · intro i
    simp [Six.mono,project,Degree.value,Shape.project,Nat.add_eq]

#print axioms common_ok
#print axioms mixed_ok
end
end D4.Credit.Triple
