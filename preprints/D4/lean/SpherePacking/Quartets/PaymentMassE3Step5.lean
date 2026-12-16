import PaymentPass
import PaymentMassE3Base
import PaymentMassE4Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E3Step5

def factor : Plan := formPlan% "+ x5 x5 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 8 3693938080911982426151160009388463794226225556606135625120152506648036416077863494820087461395460841325621374091264 E4Base.raw E3Base.raw 2 "+ x5 x5 -196 x6 x6 196"
theorem pass : Plan.update 512 8 3693938080911982426151160009388463794226225556606135625120152506648036416077863494820087461395460841325621374091264 E4Base.raw E3Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price E3.members +
  Atom.eval x 3 4 (.edge 5) * ((x.image 1 8 7).price E4.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 10 2393671876430964612145951686083724538658594160680775885077858824307927597618455544643416674984258625179002650411139072 result
      (((16777216:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=8) (K:=16777216) (L:=65536)
    test (by decide) (by decide) (E3Base.value (x.image 1 8 7)) (E4Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E3Step5
end
end D4.Quartet.CertMass
