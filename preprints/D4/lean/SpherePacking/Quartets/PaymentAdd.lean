import PaymentDigits

namespace D4.Seed.Unsigned
variable {w b e d a c : ℕ} {u v : ℝ} {xs : List ℝ}

theorem join_add (k p q r s : ℕ) :
    join k (p+r) (q+s) = join k p q + join k r s := by
  simp only [join_eq]
  ring

theorem Digits.add (h : Digits w xs d b a u) (r : Digits w xs d e c v) :
    Digits w xs d (b+e) (a+c) (u+v) := by
  induction h generalizing c v with
  | @nil d b a h =>
    cases r with
    | nil k =>
      convert (Digits.nil (w:=w) (d:=d) (b:=b+e) (a:=a+c) (Nat.add_le_add h k |>.trans (Nat.mul_add 2 b e).ge)) using 1
      push_cast
      ring
  | @zero x xs b a h =>
    cases r with
    | zero k =>
      convert Digits.zero (x:=x) (xs:=xs) (w:=w) (b:=b+e) (a:=a+c) (Nat.add_le_add h k |>.trans (Nat.mul_add 2 b e).ge) using 1
      push_cast
      ring
  | step _ _ p q =>
    cases r with
    | step h r =>
      rw [←join_add]
      convert Digits.step (p h) (q r) using 1
      ring

#print axioms Digits.add
end D4.Seed.Unsigned
