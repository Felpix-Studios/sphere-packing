import PaymentPass
import PaymentMassE2Step4
import PaymentMassE3Step4

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E2Step3

def factor : Plan := formPlan% "+ x3 x3 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 3) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 10 6058981937215879174494440205399427738479566469223213959103330149029441731471715597378648458553904644984350458853195776 E3Step4.result E2Step4.result 2 "+ x3 x3 -196 x6 x6 196"
theorem pass : Plan.update 512 10 6058981937215879174494440205399427738479566469223213959103330149029441731471715597378648458553904644984350458853195776 E3Step4.result E2Step4.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E2Step4.charge x +
  Atom.eval x 3 4 (.edge 3) * (E3Step4.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 12 3926220295315889705072397253098829174534759072056642645498957936571078241993671707101364201142930209949859097336870862848 result
      (((4294967296:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=10) (K:=4294967296) (L:=16777216)
    test (by decide) (by decide) (E2Step4.value x) (E3Step4.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E2Step3
end
end D4.Quartet.CertMass
