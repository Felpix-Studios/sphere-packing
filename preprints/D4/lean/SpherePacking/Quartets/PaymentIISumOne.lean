import PaymentRoll
import PaymentStage
import CountSeedDataIIOne00
import CountSeedDataIIOne10
import CountSeedDataIIOne20
import CountSeedDataIIOne21
import CountSeedDataIIOne30
import CountSeedDataIIOne31
import CountSeedDataIIOne32
import CountSeedDataIIOne40
import CountSeedDataIIOne41
import CountSeedDataIIOne42

namespace D4.Quartet.CertII
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace One
def members : List Frac := [Cache.IIOne00.repr, Cache.IIOne10.repr, Cache.IIOne20.repr, Cache.IIOne21.repr, Cache.IIOne30.repr, Cache.IIOne31.repr, Cache.IIOne32.repr, Cache.IIOne40.repr, Cache.IIOne41.repr, Cache.IIOne42.repr]

def raw : ℤ := sumWords% [Cache.IIOne00.word, Cache.IIOne10.word, Cache.IIOne20.word, Cache.IIOne21.word, Cache.IIOne30.word, Cache.IIOne31.word, Cache.IIOne32.word, Cache.IIOne40.word, Cache.IIOne41.word, Cache.IIOne42.word]
def full : ℤ := symWord% 384 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 16 raw

theorem joinOK : Cache.IIOne00.word + (Cache.IIOne10.word + (Cache.IIOne20.word + (Cache.IIOne21.word + (Cache.IIOne30.word + (Cache.IIOne31.word + (Cache.IIOne32.word + (Cache.IIOne40.word + (Cache.IIOne41.word + (Cache.IIOne42.word + (0)))))))))) = raw := by decide +kernel

theorem symOK : Unsigned.sym 384 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 16 raw = full := by decide +kernel

theorem assembled :
    Rotate.Represents 384 16 23485425827738332278894805967893370273756825489083198707072909715322090251146084434636989983847687030319349760 raw ((2:ℝ)^304) (Orbit.combine members) := by
  rw [←joinOK]
  exact Rotate.attach (Rotate.dyadic (p:=Cache.IIOne00.repr) Cache.IIOne00.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne10.repr) Cache.IIOne10.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne20.repr) Cache.IIOne20.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne21.repr) Cache.IIOne21.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne30.repr) Cache.IIOne30.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne31.repr) Cache.IIOne31.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne32.repr) Cache.IIOne32.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne40.repr) Cache.IIOne40.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne41.repr) Cache.IIOne41.packed rfl)
    (Rotate.attach (Rotate.dyadic (p:=Cache.IIOne42.repr) Cache.IIOne42.packed rfl)
    (Rotate.blank 384 16 ((2:ℝ)^304)))))))))))

theorem packed :
    Rotate.Represents 384 16 563650219865719974693475343229440886570163811737996768969749833167730166027506026431287759612344488727664394240 full (24 * (2:ℝ)^304) (S4.sym4 (Orbit.combine members)) :=
  Rotate.symmetric assembled (by decide) symOK

#print axioms joinOK
#print axioms symOK
#print axioms packed
end One
end
end D4.Quartet.CertII
