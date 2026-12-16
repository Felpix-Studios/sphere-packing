import CreditFlatTable
import CreditOrbits
import CreditPartition

/-! Independent input data for the price tests and the cancellation
bound. Positivity from the eleven Gram sums is used at the final step. -/
noncomputable section
namespace D4.Pin.Charge.Quartet
open Six Six.Frac

def edge : ℕ → Frac
  | 0 => G3.coeff
  | 1 => G4.coeff
  | 2 => G5.coeff
  | 3 => G6.coeff
  | 4 => G7.coeff
  | _ => G8.coeff

def extra :=
  S4.part .one 20001 40000 G1.coeff + S4.part .det4 20001 40000 G2.coeff +
    S4.part (.em 1) 20001 40000 G9.coeff + S4.part (.em 2) 20001 40000 G10.coeff +
    S4.part (.em 3) 20001 40000 G11.coeff

end D4.Pin.Charge.Quartet
