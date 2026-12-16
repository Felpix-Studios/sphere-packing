import SpinCalls

/-! Compare a whole column with the proposed sparse rows. Bound all
coefficient sums before interpreting the integer equality. -/
namespace D4.Spin.Digits
open Sparse

def amplitude (w : List ℤ) := (w.map Int.natAbs).sum

def rowMass (v : Poly) :=
  (v.map fun u => (u.2 * phase (u.1.b+u.1.d)).natAbs).sum

def trial (p : Rad) (D s m i j : ℕ) (P : State) (v : Poly) :=
  decide (0 < p.width) &&
  decide (2 * P.w < 2 ^ p.width) &&
  v.all (fun u => legal s m i j u.1) &&
  decide (D * amplitude (weights s m i) * P.w + denom s m * rowMass v < 2 ^ p.width) &&
  equal p D s m i P.v.1 v

def column (p : Rad) (D s m j : ℕ) (P : State) (src : Raw) :=
  (List.range (s+1)).all fun i =>
    if j ≤ i ∧ (m+i)%2 = 0 then trial p D s m i j P (src (m+s) m i j)
    else true

end D4.Spin.Digits
