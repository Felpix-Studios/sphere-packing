import PaymentPass
import PaymentMassM1Step2
import PaymentMassM2Step2

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M1Step1

def factor : Plan := formPlan% "+ x4 x2 x0 686 x6 + + x0 x0 -392 x2 + x0 -98 x2 -392 + x4 + x0 -98 + x2 -98 x4 -392 x6 + + x0 126 x2 126 + x4 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 0 2 4) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 10 2880122888368182665863371796560081947256451578004681279414306587755900865215333310412779172687965467912332403543843536896 M2Step2.result M1Step2.result 3 "+ x4 x2 x0 686 x6 + + x0 x0 -392 x2 + x0 -98 x2 -392 + x4 + x0 -98 + x2 -98 x4 -392 x6 + + x0 126 x2 126 + x4 126 x6 486"
theorem pass : Plan.update 512 10 2880122888368182665863371796560081947256451578004681279414306587755900865215333310412779172687965467912332403543843536896 M2Step2.result M1Step2.result factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := M1Step2.charge x +
  Atom.eval x 3 4 (.minor 0 2 4) * (M2Step2.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 13 10172594041716421175829429185450209437709786973512534278891330867953841855940557252377936037933894032666358049316855372316672 result
      (((549755813888:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=10) (K:=549755813888) (L:=1073741824)
    test (by decide) (by decide) (M1Step2.value x) (M2Step2.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M1Step1
end
end D4.Quartet.CertMass
