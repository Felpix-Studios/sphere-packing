import SpinCertMassPair
import SpinCertUPair
import SpinCertIIPair
import SpinCertIIMix
import SpinCertIISelf
import SpinCertMatchPair
import SpinCertMatchMix
import SpinCertMatchSelf

/-!
# Certified six-coordinate expansion of a packed spinor bank

For the four named inputs we have separate kernel proofs of the
six-variable identity. A cache is selected by equality of the full
input and both flags. Every other input uses the direct expansion.
-/

namespace D4.Packed
deriving instance DecidableEq for Data
deriving instance DecidableEq for Matrix
deriving instance DecidableEq for Spin
end D4.Packed

namespace D4.Kernel
open Six
open Spin.Sparse (raw14 table14 denom14)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def expand (L : List Packed.Spin) : Bool → Bool → Poly
  | false, false =>
    if L = SpinMass.raw then SpinLiteral.Mass.pair else
    if L = SpinU.raw then SpinLiteral.U.pair else
    if L = SpinII.raw then SpinLiteral.II.pair else
    if L = SpinMatch.raw then SpinLiteral.Match.pair else
    expandFrom raw14 L false false
  | false, true =>
    if L = SpinII.raw then SpinLiteral.II.mix else
    if L = SpinMatch.raw then SpinLiteral.Match.mix else
    expandFrom raw14 L false true
  | true, false => expandFrom raw14 L true false
  | true, true =>
    if L = SpinII.raw then SpinLiteral.II.self else
    if L = SpinMatch.raw then SpinLiteral.Match.self else
    expandFrom raw14 L true true

namespace Pack

/-- The first entry quickly refutes an incorrect match. -/
def firstDigit : List Packed.Spin → ℤ
  | [] => 0
  | r::_ => Packed.decode r.mat.g 0

theorem distinguish {L K : List Packed.Spin}
    (h : firstDigit L ≠ firstDigit K) : L ≠ K :=
  fun e => h (congrArg firstDigit e)

theorem prefer {L K : List Packed.Spin} {p q : Bool} {P Q : Poly}
    (a : Verified K p q P) (b : Verified L p q Q) :
    Verified L p q (if L = K then P else Q) := by
  split
  · rename_i h
    rw [h]
    exact a
  · exact b

theorem expand_verified (L : List Packed.Spin) (p q : Bool) :
    Verified L p q (expand L p q) := by
  cases p <;> cases q <;> rw [expand]
  · exact prefer MassPair.verified (prefer UPair.verified
      (prefer IIPair.verified (prefer MatchPair.verified (fallback L false false))))
  · exact prefer IIMix.verified (prefer MatchMix.verified (fallback L false true))
  · exact fallback L true false
  · exact prefer IISelf.verified (prefer MatchSelf.verified (fallback L true true))

end Pack

theorem expand_eq (u v a b c d : ℝ) (L : List Packed.Spin) (p q : Bool) :
    eval u v a b c d (expand L p q) / denominator denom14 p q =
      value (L.map Packed.Spin.part) table14 p q u v a b c d :=
  Pack.expand_verified L p q u v a b c d

#print axioms expand_eq
end D4.Kernel
