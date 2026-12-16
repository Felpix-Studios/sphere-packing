import PaymentBumpOps
import PaymentDigits
import CountSeedBump

/-! Multiplication by any variable or the auxiliary unit coordinate
by interleaving the encoded word with the missing zero coefficients. -/
namespace D4.Seed.Unsigned

variable {w b d : ℕ} {z : ℕ} {u x : ℝ} {xs : List ℝ}

theorem Digits.empty (w b : ℕ) (xs : List ℝ) (d : ℕ) :
    Digits w xs d b (fill w b xs.length d) 0 := by
  induction xs generalizing d with
  | nil => simpa [fill] using (Digits.nil (w:=w) (d:=d) (a:=b) (b:=b) (by omega))
  | cons x xs ih =>
    induction d with
    | zero => simpa [fill] using (Digits.zero (w:=w) (x:=x) (xs:=xs) (a:=b) (b:=b) (by omega))
    | succ d hd =>
      simp only [List.length_cons,fill_succ] at hd ⊢
      simpa using Digits.step hd (ih (d+1))

theorem Digits.bump (h : Digits w xs d b z u) (hf : Fits w b) (j : ℕ) :
    Digits w xs (d+1) b (Unsigned.bump w b xs.length j d z) (var xs j*u) := by
  induction xs generalizing d z u j with
  | nil =>
    cases h with
    | nil t => simpa [Unsigned.bump,var] using (Digits.nil (w:=w) (d:=d+1) t)
  | cons x xs ih =>
    cases j with
    | zero =>
      simpa [Unsigned.bump,var] using (Digits.step h (Digits.empty w b xs (d+1)))
    | succ j =>
      simp only [List.length_cons,Unsigned.bump]
      change Digits w _ _ _ _ (var xs j*u)
      induction d generalizing z u with
      | zero =>
        cases h with
        | zero t =>
          have H : Digits w xs 0 b z ((z:ℝ)-b) := by
            cases xs with
            | nil => exact .nil t
            | cons => exact .zero t
          have e := Digits.step (Digits.empty w b (x::xs) 0) (ih H j)
          simpa [bits,slots,bumpTail,fill] using e
      | succ d hd =>
        cases h with
        | step A C =>
          have small := A.small hf
          simp only [List.length_cons] at small
          rw [bumpTail,lo_join small,hi_join small]
          convert Digits.step (hd A) (ih C j) using 1
          ring

theorem timesVar_rep {a : ℤ} (h : Rep w xs d b a u) (hf : Fits w b) (j : ℕ) :
    Rep w xs (d+1) b (timesVar w b xs.length j d a) (var xs j*u) :=
  ((lift h).bump hf j).rep

#print axioms timesVar_rep
end D4.Seed.Unsigned
