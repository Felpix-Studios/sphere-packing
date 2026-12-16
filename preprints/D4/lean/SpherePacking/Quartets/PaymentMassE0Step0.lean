import PaymentPass
import PaymentMassE0Step1
import PaymentMassE1Step1

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E0Step0

def factor : Plan := formPlan% "+ x0 x0 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 0) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 14 6563930833540059701048483714651499123498464445996710827895537404574662172286928394915235607882137892779179736661494312468480 E1Step1.result E0Step1.result 2 "+ x0 x0 -196 x6 x6 196"
theorem pass : Plan.update 512 14 6563930833540059701048483714651499123498464445996710827895537404574662172286928394915235607882137892779179736661494312468480 E1Step1.result E0Step1.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E0Step1.charge x +
  Atom.eval x 3 4 (.edge 0) * (E1Step1.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 4607422651421136811018168094545720323855115668733241209403237668033825388848974325594461496098092889556793563396048322851504128 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=14) (K:=281474976710656) (L:=1099511627776)
    test (by decide) (by decide) (E0Step1.value x) (E1Step1.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E0Step0
end
end D4.Quartet.CertMass
