import PaymentRoll
import PaymentStage
import CountSeedDataUOne00
import CountSeedDataUOne10
import CountSeedDataUOne20
import CountSeedDataUOne21
import CountSeedDataUOne30
import CountSeedDataUOne31
import CountSeedDataUOne32
import CountSeedDataUOne40
import CountSeedDataUOne41
import CountSeedDataUOne42

namespace D4.Quartet.CertU
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace One
def members : List Frac := [Cache.UOne00.repr, Cache.UOne10.repr, Cache.UOne20.repr, Cache.UOne21.repr, Cache.UOne30.repr, Cache.UOne31.repr, Cache.UOne32.repr, Cache.UOne40.repr, Cache.UOne41.repr, Cache.UOne42.repr]

def raw : ℤ := sumWords% [Cache.UOne00.word, Cache.UOne10.word, Cache.UOne20.word, Cache.UOne21.word, Cache.UOne30.word, Cache.UOne31.word, Cache.UOne32.word, Cache.UOne40.word, Cache.UOne41.word, Cache.UOne42.word]
def full : ℤ := symWord% 384 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 16 raw

theorem joinOK : Cache.UOne00.word + (Cache.UOne10.word + (Cache.UOne20.word + (Cache.UOne21.word + (Cache.UOne30.word + (Cache.UOne31.word + (Cache.UOne32.word + (Cache.UOne40.word + (Cache.UOne41.word + (Cache.UOne42.word + (0)))))))))) = raw := by decide +kernel

theorem symOK : Unsigned.sym 384 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 16 raw = full := by decide +kernel

theorem assembled :
    Rotate.Represents 384 16 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 raw ((2:ℝ)^304) (Orbit.combine members) := by
  rw [←joinOK]
  exact Rotate.attach (Rotate.dyadic (p:=Cache.UOne00.repr) Cache.UOne00.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne10.repr) Cache.UOne10.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne20.repr) Cache.UOne20.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne21.repr) Cache.UOne21.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne30.repr) Cache.UOne30.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne31.repr) Cache.UOne31.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne32.repr) Cache.UOne32.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne40.repr) Cache.UOne40.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne41.repr) Cache.UOne41.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.UOne42.repr) Cache.UOne42.packed rfl)
    (Rotate.blank 384 16 ((2:ℝ)^304)))))))))))

theorem packed :
    Rotate.Represents 384 16 563650219865719974693475343229440886570163811737996768969749833167730166027506026431287759612344488727664394240 full (24 * (2:ℝ)^304) (S4.sym4 (Orbit.combine members)) :=
  Rotate.symmetric assembled (by decide) symOK

#print axioms joinOK
#print axioms symOK
#print axioms packed
end One
end
end D4.Quartet.CertU
