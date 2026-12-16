import PaymentPass
import PaymentMassM2Step3
import PaymentMassM3Step3

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M2Step2

def factor : Plan := formPlan% "+ x5 x2 x1 686 x6 + + x1 x1 -392 x2 + x1 -98 x2 -392 + x5 + x1 -98 + x2 -98 x5 -392 x6 + + x1 126 x2 126 + x5 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 1 2 5) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 7 815436831361320120572868572072503382575439291620804439245273665842554038849188366481534307103047980722630918330646528 M3Step3.result M2Step3.result 3 "+ x5 x2 x1 686 x6 + + x1 x1 -392 x2 + x1 -98 x2 -392 + x5 + x1 -98 + x2 -98 x5 -392 x6 + + x1 126 x2 126 + x5 126 x6 486"
theorem pass : Plan.update 512 7 815436831361320120572868572072503382575439291620804439245273665842554038849188366481534307103047980722630918330646528 M3Step3.result M2Step3.result factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := M2Step3.charge x +
  Atom.eval x 3 4 (.minor 1 2 5) * (M3Step3.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 10 2880122888368182665863371796560081947256451578004681279414306587755900865215333310412779172687965467912332403543843536896 result
      (((1073741824:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=7) (K:=1073741824) (L:=2097152)
    test (by decide) (by decide) (M2Step3.value x) (M3Step3.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M2Step2
end
end D4.Quartet.CertMass
