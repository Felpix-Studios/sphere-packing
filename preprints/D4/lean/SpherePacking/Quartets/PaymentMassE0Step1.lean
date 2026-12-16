import PaymentPass
import PaymentMassE0Step2
import PaymentMassE1Step2

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E0Step1

def factor : Plan := formPlan% "+ x1 x1 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 1) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 14 2668138745512868141190397540264185875066349756748507162899196392012009786668707643543906979298065391956432047328984198807552 E1Step2.result E0Step2.result 2 "+ x1 x1 -196 x6 x6 196"
theorem pass : Plan.update 512 14 2668138745512868141190397540264185875066349756748507162899196392012009786668707643543906979298065391956432047328984198807552 E1Step2.result E0Step2.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E0Step2.charge x +
  Atom.eval x 3 4 (.edge 1) * (E1Step2.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 2034361764673433408207162478402332667443717605902530564868187005440557817312498394787689137808294835587355106624742552363859968 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=14) (K:=281474976710656) (L:=1099511627776)
    test (by decide) (by decide) (E0Step2.value x) (E1Step2.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E0Step1
end
end D4.Quartet.CertMass
