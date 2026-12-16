import CountOnlyQuartet
import CountFourthMass
import CountFourthII
import CountFourthU

/-! `payload` collects the quartet inequalities for dispersion (Mass),
    the marked estimate (II) and the harmonic upper bound (U).
    `countInputs` specializes the certificates to any realized star. -/
noncomputable section
namespace D4.Tuple

theorem payload : Quartets where
  mass := Quartet.CertMass.fourth
  rowII := Quartet.CertII.fourth
  top := Quartet.CertU.fourth

theorem verified : Checks := payload.checks

theorem countInputs {ι : Type*} [DecidableEq ι] {S : Finset ι} {t : ι → ι → ℝ}
    (h : Physical.Realized S t) : Short.Inputs S t :=
  verified.inputs h

#print axioms payload
#print axioms verified
#print axioms countInputs
end D4.Tuple
