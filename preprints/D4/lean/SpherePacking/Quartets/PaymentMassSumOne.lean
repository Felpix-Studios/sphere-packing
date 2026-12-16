import PaymentRoll
import PaymentStage
import CountSeedDataMassOne00
import CountSeedDataMassOne10
import CountSeedDataMassOne20
import CountSeedDataMassOne21
import CountSeedDataMassOne30
import CountSeedDataMassOne31
import CountSeedDataMassOne32
import CountSeedDataMassOne40
import CountSeedDataMassOne41
import CountSeedDataMassOne42

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace One
def members : List Frac := [Cache.MassOne00.repr, Cache.MassOne10.repr, Cache.MassOne20.repr, Cache.MassOne21.repr, Cache.MassOne30.repr, Cache.MassOne31.repr, Cache.MassOne32.repr, Cache.MassOne40.repr, Cache.MassOne41.repr, Cache.MassOne42.repr]

def raw : ℤ := sumWords% [Cache.MassOne00.word, Cache.MassOne10.word, Cache.MassOne20.word, Cache.MassOne21.word, Cache.MassOne30.word, Cache.MassOne31.word, Cache.MassOne32.word, Cache.MassOne40.word, Cache.MassOne41.word, Cache.MassOne42.word]
def full : ℤ := symWord% 384 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 16 raw

theorem joinOK : Cache.MassOne00.word + (Cache.MassOne10.word + (Cache.MassOne20.word + (Cache.MassOne21.word + (Cache.MassOne30.word + (Cache.MassOne31.word + (Cache.MassOne32.word + (Cache.MassOne40.word + (Cache.MassOne41.word + (Cache.MassOne42.word + (0)))))))))) = raw := by decide +kernel

theorem symOK : Unsigned.sym 384 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 16 raw = full := by decide +kernel

theorem assembled :
    Rotate.Represents 384 16 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 raw ((2:ℝ)^304) (Orbit.combine members) := by
  rw [←joinOK]
  exact Rotate.attach (Rotate.dyadic (p:=Cache.MassOne00.repr) Cache.MassOne00.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne10.repr) Cache.MassOne10.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne20.repr) Cache.MassOne20.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne21.repr) Cache.MassOne21.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne30.repr) Cache.MassOne30.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne31.repr) Cache.MassOne31.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne32.repr) Cache.MassOne32.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne40.repr) Cache.MassOne40.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne41.repr) Cache.MassOne41.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.MassOne42.repr) Cache.MassOne42.packed rfl)
    (Rotate.blank 384 16 ((2:ℝ)^304)))))))))))

theorem packed :
    Rotate.Represents 384 16 563650219865719974693475343229440886570163811737996768969749833167730166027506026431287759612344488727664394240 full (24 * (2:ℝ)^304) (S4.sym4 (Orbit.combine members)) :=
  Rotate.symmetric assembled (by decide) symOK

#print axioms joinOK
#print axioms symOK
#print axioms packed
end One
end
end D4.Quartet.CertMass
