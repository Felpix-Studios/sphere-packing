import PaymentRoll
import PaymentStage
import CountSeedDataMassEm1

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M1
def members : List Frac := [Cache.MassEm1.repr]

def raw : ℤ := sumWords% [Cache.MassEm1.word]
def full : ℤ := symWord% 384 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976 12 raw

theorem joinOK : Cache.MassEm1.word + (0) = raw := by decide +kernel

theorem symOK : Unsigned.sym 384 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976 12 raw = full := by decide +kernel

theorem assembled :
    Rotate.Represents 384 12 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976 raw ((2:ℝ)^304) (Orbit.combine members) := by
  rw [←joinOK]
  exact Rotate.attach (Rotate.dyadic (p:=Cache.MassEm1.repr) Cache.MassEm1.packed rfl)
    (Rotate.blank 384 12 ((2:ℝ)^304))

theorem packed :
    Rotate.Represents 384 12 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 full (24 * (2:ℝ)^304) (S4.sym4 (Orbit.combine members)) :=
  Rotate.symmetric assembled (by decide) symOK

#print axioms joinOK
#print axioms symOK
#print axioms packed
end M1
end
end D4.Quartet.CertMass
