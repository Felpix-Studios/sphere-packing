import CreditSpinFold

namespace D4.Credit.Triple
open Kernel.SpinLiteral

variable {f g : ℕ} {s : Shape} {p q r t : List Nat}

theorem Correct.combine (i : ℕ) (a : Correct s (decode f (p.take i)) (decode g q))
    (b : Correct s (decode f (p.drop i)) (decode g r)) :
    Correct s (decode f p) (decode g (q ++ r)) := by
  intro x y z
  have split (k : ℕ) (u v : List ℕ) (h : Six.Exp → ℝ) :
      Six.apply h (decode k (u ++ v)) =
        Six.apply h (decode k u) + Six.apply h (decode k v) := by
    simp only [Six.apply,decode,List.flatMap_append,List.map_append,List.sum_append]
  conv_lhs => rw [← List.take_append_drop i p]
  rw [split,split,a,b]

theorem Correct.thenPlain (a : Correct s (decode f p) (decode g q))
    (b : Correct .plain (decode g q) (decode g t)) :
    Correct s (decode f p) (decode g t) := by
  intro x y z
  exact (a x y z).trans (b x y z)

#print axioms Correct.combine
end D4.Credit.Triple
