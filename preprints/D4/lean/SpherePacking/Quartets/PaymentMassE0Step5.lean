import PaymentPass
import PaymentMassE0Base
import PaymentMassE1Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E0Step5

def factor : Plan := formPlan% "+ x5 x5 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 14 185921991222257418455226180384216854951738817083704092923807473670926628785212566013334465436169923863385028382037819523072 E1Base.raw E0Base.raw 2 "+ x5 x5 -196 x6 x6 196"
theorem pass : Plan.update 512 14 185921991222257418455226180384216854951738817083704092923807473670926628785212566013334465436169923863385028382037819523072 E1Base.raw E0Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price One.members +
  Atom.eval x 3 4 (.edge 5) * ((x.image 1 8 7).price E1.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 231534853068784571782908336638478056699898740208239497054448240544860628380518048875272520956510278517868822011764431246065664 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=14) (K:=281474976710656) (L:=1099511627776)
    test (by decide) (by decide) (E0Base.value (x.image 1 8 7)) (E1Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E0Step5
end
end D4.Quartet.CertMass
