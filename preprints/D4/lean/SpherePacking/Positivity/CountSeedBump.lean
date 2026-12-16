import CountSeedRead

/-! Multiplication by a variable in the simplex layout. -/

namespace D4.Seed

variable {w b d : ℕ} {z : ℤ} {u x : ℝ} {xs : List ℝ}

def var (xs : List ℝ) (j : ℕ) := xs[j]?.getD 1

theorem Rep.const {z : ℤ} {b : ℕ} (w : ℕ) (xs : List ℝ) (hz : z.natAbs ≤ b) :
    Rep w xs 0 b z z := by
  cases xs
  · exact .nil hz
  · exact .zero hz

theorem Rep.leading (h : Rep w (x::xs) d b z u) :
    Rep w (x::xs) (d+1) b z (x*u) := by
  simpa [join_eq] using Rep.step h ((Rep.empty w xs (d+1)).weaken (Nat.zero_le b))

theorem Rep.trailing (h : Rep w xs (d+1) b z u) (x : ℝ) :
    Rep w (x::xs) (d+1) b (Int.shiftLeft z (bits w (xs.length+1) d)) u := by
  have t := Rep.step ((Rep.empty w (x::xs) d).weaken (Nat.zero_le b)) h
  simpa [join_eq, show Int.shiftLeft z (bits w (xs.length+1) d) =
      z * 2 ^ bits w (xs.length+1) d from Int.shiftLeft_eq _ _] using t

theorem Rep.bump (h : Rep w xs d b z u) (hw : 0 < w) (hf : Fits w b) (j : ℕ) :
    Rep w xs (d+1) b (Seed.bump w xs.length j d z) (var xs j*u) := by
  induction xs generalizing d z u j with
  | nil =>
    cases h with
    | nil t => simpa [Seed.bump,var] using (Rep.nil (w:=w) (d:=d+1) t)
  | cons x xs ih =>
    cases j with
    | zero => simpa [Seed.bump,var] using h.leading
    | succ j =>
      simp only [List.length_cons,Seed.bump]
      change Rep w _ _ _ _ (var xs j*u)
      induction d generalizing z u with
      | zero =>
        cases h with
        | zero t =>
          have a := (ih (Rep.const w xs t) j).trailing x
          simpa [bits,slots,bumpTail] using a
      | succ d hd =>
        cases h with
        | @step _ _ _ _ p q a c A C =>
          have small := A.small hw hf
          simp only [List.length_cons] at small
          rw [bumpTail,low_join small,high_join small]
          convert Rep.step (hd A) (ih C j) using 1
          ring

#print axioms Rep.bump
end D4.Seed
