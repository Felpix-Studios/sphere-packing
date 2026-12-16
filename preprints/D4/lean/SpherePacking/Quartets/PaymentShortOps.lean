import PaymentBumpOps

namespace D4.Seed.Unsigned

/-! In the last variable a degree lift consists of a single digit insertion. -/
def raise (w b : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, z => z
  | n+1, 0, d, z => join (bits w (n+1) d) z (fill w b n (d+1))
  | 1, _+1, _, z => join w b z
  | n+2, j+1, d, z => bumpTail w b (n+2) (raise w b (n+1) j) d z

end D4.Seed.Unsigned
