import PaymentPass
import PaymentMassE3Step4
import PaymentMassE4Step4

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E3Step3

def factor : Plan := formPlan% "+ x3 x3 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 3) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 8 23667898192249528025368907052341514603435806520403179527747383394646256763561389052260345541226190019470118979895296 E4Step4.result E3Step4.result 2 "+ x3 x3 -196 x6 x6 196"
theorem pass : Plan.update 512 8 23667898192249528025368907052341514603435806520403179527747383394646256763561389052260345541226190019470118979895296 E4Step4.result E3Step4.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E3Step4.charge x +
  Atom.eval x 3 4 (.edge 3) * (E4Step4.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 10 15336798028577694160439051769917301463026402625221260333980304439730774382787780105864703910714571132616637098972151808 result
      (((16777216:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=8) (K:=16777216) (L:=65536)
    test (by decide) (by decide) (E3Step4.value x) (E4Step4.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E3Step3
end
end D4.Quartet.CertMass
