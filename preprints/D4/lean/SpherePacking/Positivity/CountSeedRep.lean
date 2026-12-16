import CountSeedCode
import CountDominance

/-!
## Semantics of the dense word

`Rep w xs d b z v` states that z is the signed word for a polynomial
of degree at most d, evaluated at xs, with value v. Each coefficient has
absolute value at most b. The bound may temporarily exceed a half-digit.
Whenever we read a word we first prove that each digit fits.
-/

namespace D4.Seed

inductive Rep (w : ℕ) : List ℝ → ℕ → ℕ → ℤ → ℝ → Prop
  | nil {d b : ℕ} {z : ℤ} (h : z.natAbs ≤ b) : Rep w [] d b z z
  | zero {x : ℝ} {xs : List ℝ} {b : ℕ} {z : ℤ} (h : z.natAbs ≤ b) :
      Rep w (x::xs) 0 b z z
  | step {x : ℝ} {xs : List ℝ} {d b : ℕ} {p q : ℤ} {a c : ℝ}
      (hp : Rep w (x::xs) d b p a) (hq : Rep w xs (d+1) b q c) :
      Rep w (x::xs) (d+1) b (join (bits w (xs.length+1) d) p q) (x*a+c)

variable {w b e d : ℕ} {z y : ℤ} {u v x : ℝ} {xs : List ℝ}

theorem slots_succ (n d : ℕ) :
    slots (n+1) (d+1) = slots (n+1) d + slots n (d+1) := by
  simp [slots]

theorem bits_succ (w n d : ℕ) :
    bits w (n+1) (d+1) = bits w (n+1) d + bits w n (d+1) := by
  simp [bits, slots_succ, Nat.mul_add]

theorem join_eq (k : ℕ) (p q : ℤ) : join k p q = p + q * (2:ℤ)^k := by
  change p + q <<< k = _
  rw [Int.shiftLeft_eq]

theorem join_add (k : ℕ) (p q r s : ℤ) :
    join k (p+r) (q+s) = join k p q + join k r s := by
  simp only [join_eq]
  ring

theorem join_mul (k : ℕ) (c p q : ℤ) :
    join k (c*p) (c*q) = c * join k p q := by
  simp only [join_eq]
  ring

theorem Rep.weaken (h : Rep w xs d b z u) (hbe : b ≤ e) : Rep w xs d e z u := by
  induction h with
  | nil h => exact .nil (h.trans hbe)
  | zero h => exact .zero (h.trans hbe)
  | step _ _ p q => exact .step (p hbe) (q hbe)

theorem Rep.add (h : Rep w xs d b z u) (r : Rep w xs d e y v) :
    Rep w xs d (b+e) (z+y) (u+v) := by
  induction h generalizing y v with
  | nil h =>
    cases r with
    | nil k =>
      rw [← Int.cast_add]
      exact .nil ((Int.natAbs_add_le _ _).trans (Nat.add_le_add h k))
  | zero h =>
    cases r with
    | zero k =>
      rw [← Int.cast_add]
      exact .zero ((Int.natAbs_add_le _ _).trans (Nat.add_le_add h k))
  | step _ _ p q =>
    cases r with
    | step h r =>
      rw [← join_add]
      convert Rep.step (p h) (q r) using 1
      ring

theorem Rep.scale (h : Rep w xs d b z u) (c : ℤ) :
    Rep w xs d (c.natAbs*b) (c*z) ((c:ℝ)*u) := by
  induction h with
  | nil h =>
    rw [← Int.cast_mul]
    exact .nil (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ h)
  | zero h =>
    rw [← Int.cast_mul]
    exact .zero (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ h)
  | step _ _ p q =>
    rw [← join_mul]
    convert Rep.step p q using 1
    ring

theorem Rep.empty (w : ℕ) (xs : List ℝ) (d : ℕ) : Rep w xs d 0 0 0 := by
  induction xs generalizing d with
  | nil => simpa using (Rep.nil (w:=w) (z:=0) (d:=d) (b:=0) (by decide))
  | cons x xs ih =>
    induction d with
    | zero => simpa using (Rep.zero (w:=w) (x:=x) (xs:=xs) (b:=0) (z:=0) (by decide))
    | succ d hd => simpa [join_eq] using Rep.step hd (ih (d+1))

end D4.Seed
