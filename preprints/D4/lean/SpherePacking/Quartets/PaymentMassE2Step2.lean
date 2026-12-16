import PaymentPass
import PaymentMassE2Step3
import PaymentMassE3Step3

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E2Step2

def factor : Plan := formPlan% "+ x2 x2 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 2) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 10 15336798028577694160439051769917301463026402625221260333980304439730774382787780105864703910714571132616637098972151808 E3Step3.result E2Step3.result 2 "+ x2 x2 -196 x6 x6 196"
theorem pass : Plan.update 512 10 15336798028577694160439051769917301463026402625221260333980304439730774382787780105864703910714571132616637098972151808 E3Step3.result E2Step3.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E2Step3.charge x +
  Atom.eval x 3 4 (.edge 2) * (E3Step3.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 12 9938245122518345815964505546906411348041108901143376696419237276945541800046481508600328134143042093935580840133954371584 result
      (((4294967296:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=10) (K:=4294967296) (L:=16777216)
    test (by decide) (by decide) (E2Step3.value x) (E3Step3.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E2Step2
end
end D4.Quartet.CertMass
