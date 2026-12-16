import PaymentPass
import PaymentMassE1Step3
import PaymentMassE2Step3

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E1Step2

def factor : Plan := formPlan% "+ x2 x2 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 2) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 12 3926220295315889705072397253098829174534759072056642645498957936571078241993671707101364201142930209949859097336870862848 E2Step3.result E1Step3.result 2 "+ x2 x2 -196 x6 x6 196"
theorem pass : Plan.update 512 12 3926220295315889705072397253098829174534759072056642645498957936571078241993671707101364201142930209949859097336870862848 E2Step3.result E1Step3.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E1Step3.charge x +
  Atom.eval x 3 4 (.edge 2) * (E2Step3.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 14 2668138745512868141190397540264185875066349756748507162899196392012009786668707643543906979298065391956432047328984198807552 result
      (((1099511627776:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=12) (K:=1099511627776) (L:=4294967296)
    test (by decide) (by decide) (E1Step3.value x) (E2Step3.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E1Step2
end
end D4.Quartet.CertMass
