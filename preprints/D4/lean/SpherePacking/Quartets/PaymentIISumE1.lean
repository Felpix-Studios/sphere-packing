import PaymentRoll
import PaymentStage
import CountSeedDataIIEs10
import CountSeedDataIIEs11
import CountSeedDataIIEs12

namespace D4.Quartet.CertII
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E1
def members : List Frac := [Cache.IIEs10.repr, Cache.IIEs11.repr, Cache.IIEs12.repr]

def raw : ℤ := sumWords% [Cache.IIEs10.word, Cache.IIEs11.word, Cache.IIEs12.word]
def full : ℤ := symWord% 384 7045627748321499683668441790368011082127047646724959612121872914596627075343825330391096995154306109095804928 14 raw

theorem joinOK : Cache.IIEs10.word + (Cache.IIEs11.word + (Cache.IIEs12.word + (0))) = raw := by decide +kernel

theorem symOK : Unsigned.sym 384 7045627748321499683668441790368011082127047646724959612121872914596627075343825330391096995154306109095804928 14 raw = full := by decide +kernel

theorem assembled :
    Rotate.Represents 384 14 7045627748321499683668441790368011082127047646724959612121872914596627075343825330391096995154306109095804928 raw ((2:ℝ)^304) (Orbit.combine members) := by
  rw [←joinOK]
  exact Rotate.attach (Rotate.dyadic (p:=Cache.IIEs10.repr) Cache.IIEs10.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIEs11.repr) Cache.IIEs11.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIEs12.repr) Cache.IIEs12.packed rfl)
    (Rotate.blank 384 14 ((2:ℝ)^304))))

theorem packed :
    Rotate.Represents 384 14 169095065959715992408042602968832265971049143521399030690924949950319049808251807929386327883703346618299318272 full (24 * (2:ℝ)^304) (S4.sym4 (Orbit.combine members)) :=
  Rotate.symmetric assembled (by decide) symOK

#print axioms joinOK
#print axioms symOK
#print axioms packed
end E1
end
end D4.Quartet.CertII
