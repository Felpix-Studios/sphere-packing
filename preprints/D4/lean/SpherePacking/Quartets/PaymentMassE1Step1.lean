import PaymentPass
import PaymentMassE1Step2
import PaymentMassE2Step2

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E1Step1

def factor : Plan := formPlan% "+ x1 x1 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 1) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 12 9938245122518345815964505546906411348041108901143376696419237276945541800046481508600328134143042093935580840133954371584 E2Step2.result E1Step2.result 2 "+ x1 x1 -196 x6 x6 196"
theorem pass : Plan.update 512 12 9938245122518345815964505546906411348041108901143376696419237276945541800046481508600328134143042093935580840133954371584 E2Step2.result E1Step2.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E1Step2.charge x +
  Atom.eval x 3 4 (.edge 1) * (E2Step2.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 14 6563930833540059701048483714651499123498464445996710827895537404574662172286928394915235607882137892779179736661494312468480 result
      (((1099511627776:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=12) (K:=1099511627776) (L:=4294967296)
    test (by decide) (by decide) (E1Step2.value x) (E2Step2.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E1Step1
end
end D4.Quartet.CertMass
