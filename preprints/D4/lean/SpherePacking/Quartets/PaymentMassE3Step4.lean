import PaymentPass
import PaymentMassE3Step5
import PaymentMassE4Step5

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E3Step4

def factor : Plan := formPlan% "+ x4 x4 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 4) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 8 9350280767308455516195123773764548979135133440159280801085386032452842178197091971263346386657260254605479103168512 E4Step5.result E3Step5.result 2 "+ x4 x4 -196 x6 x6 196"
theorem pass : Plan.update 512 8 9350280767308455516195123773764548979135133440159280801085386032452842178197091971263346386657260254605479103168512 E4Step5.result E3Step5.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E3Step5.charge x +
  Atom.eval x 3 4 (.edge 4) * (E4Step5.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 10 6058981937215879174494440205399427738479566469223213959103330149029441731471715597378648458553904644984350458853195776 result
      (((16777216:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=8) (K:=16777216) (L:=65536)
    test (by decide) (by decide) (E3Step5.value x) (E4Step5.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E3Step4
end
end D4.Quartet.CertMass
