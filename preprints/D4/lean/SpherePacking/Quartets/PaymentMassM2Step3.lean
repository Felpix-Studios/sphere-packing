import PaymentPass
import PaymentMassM2Base
import PaymentMassM3Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M2Step3

def factor : Plan := formPlan% "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 3 4 5) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 7 118206018589183437636837120300430841415239217811396340003844880212737165314491631834242798764654746922419883970920448 M3Base.full M2Base.raw 3 "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem pass : Plan.update 512 7 118206018589183437636837120300430841415239217811396340003844880212737165314491631834242798764654746922419883970920448 M3Base.full M2Base.raw factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price M2.members +
  Atom.eval x 3 4 (.minor 3 4 5) * ((x.image 1 8 7).price M3.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 10 417503657656995901733308708901121731878624917309851872893580116911387667890784443638545565236760566129987030185291022336 result
      (((1073741824:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=7) (K:=1073741824) (L:=2097152)
    test (by decide) (by decide) (M2Base.value (x.image 1 8 7)) (M3Base.total (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M2Step3
end
end D4.Quartet.CertMass
