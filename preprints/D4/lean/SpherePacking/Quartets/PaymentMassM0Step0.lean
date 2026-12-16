import PaymentPass
import PaymentMassM0Step1
import PaymentMassM1Step1

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M0Step0

def factor : Plan := formPlan% "+ x3 x1 x0 686 x6 + + x0 x0 -392 x1 + x0 -98 x1 -392 + x3 + x0 -98 + x1 -98 x3 -392 x6 + + x0 126 x1 126 + x3 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 0 1 3) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 13 10172594041716421175829429185450209437709786973512534278891330867953841855940557252377936037933894032666358049316855372316672 M1Step1.result M0Step1.result 3 "+ x3 x1 x0 686 x6 + + x0 x0 -392 x1 + x0 -98 x1 -392 + x3 + x0 -98 + x1 -98 x3 -392 x6 + + x0 126 x1 126 + x3 126 x6 486"
theorem pass : Plan.update 512 13 10172594041716421175829429185450209437709786973512534278891330867953841855940557252377936037933894032666358049316855372316672 M1Step1.result M0Step1.result factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := M0Step1.charge x +
  Atom.eval x 3 4 (.minor 0 1 3) * (M1Step1.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 35913736812091433626654697915617353229035085878055128323781349054526383696192376743099065544931960556541234441098532614423183360 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=13) (K:=281474976710656) (L:=549755813888)
    test (by decide) (by decide) (M0Step1.value x) (M1Step1.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M0Step0
end
end D4.Quartet.CertMass
