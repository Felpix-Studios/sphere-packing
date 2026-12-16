import PaymentBump
import PaymentShortOps

namespace D4.Seed.Unsigned
variable {w b d z : ℕ} {x u : ℝ} {xs : List ℝ}

theorem Digits.shift (h : Digits w [x] d b z u) :
    Digits w [x] (d+1) b (join w b z) u := by
  induction d generalizing u z with
  | zero =>
    cases h with
    | zero hz =>
      simpa [bits,slots,fill] using Digits.step (Digits.empty w b [x] 0)
        (Digits.nil (w:=w) (d:=1) hz)
  | succ d ih =>
    cases h with
    | step A B =>
      cases B with
      | nil hq =>
        convert Digits.step (ih A) (Digits.nil hq) using 1
        simp only [List.length_nil,join_eq]
        rw [bits_succ w 0 d,show bits w 0 (d+1) = w by simp [bits,slots],pow_add]
        ring

theorem Digits.raise (h : Digits w xs d b z u) (hf : Fits w b) (j : ℕ) :
    Digits w xs (d+1) b (Unsigned.raise w b xs.length j d z) (var xs j*u) := by
  induction xs generalizing d z u j with
  | nil =>
    cases h with
    | nil t => simpa [Unsigned.raise,var] using (Digits.nil (w:=w) (d:=d+1) t)
  | cons x xs ih =>
    cases j with
    | zero =>
      simpa [Unsigned.raise,var] using (Digits.step h (Digits.empty w b xs (d+1)))
    | succ j =>
      cases xs with
      | nil => simpa [Unsigned.raise,var] using h.shift
      | cons y ys =>
        simp only [List.length_cons,Unsigned.raise]
        change Digits w _ _ _ _ (var (y::ys) j*u)
        induction d generalizing z u with
        | zero =>
          cases h with
          | zero t =>
            have e := Digits.step (Digits.empty w b (x::y::ys) 0)
              (ih (Digits.zero (x:=y) (xs:=ys) t) j)
            simpa [bits,slots,bumpTail,fill] using e
        | succ d hd =>
          cases h with
          | step A C =>
            have small := A.small hf
            simp only [List.length_cons] at small ⊢
            rw [bumpTail]
            simp only [show ys.length+2 = ys.length+1+1 from rfl,lo_join small,hi_join small]
            convert Digits.step (hd A) (ih C j) using 1
            · rfl
            ring

#print axioms Digits.raise
end D4.Seed.Unsigned
