import PaymentPass
import PaymentMassE1Step4
import PaymentMassE2Step4

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E1Step3

def factor : Plan := formPlan% "+ x3 x3 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 3) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 12 1551099375927265068670576692582253501050769016121142773530452518151537083256759192928934005389799589115993717466418118656 E2Step4.result E1Step4.result 2 "+ x3 x3 -196 x6 x6 196"
theorem pass : Plan.update 512 12 1551099375927265068670576692582253501050769016121142773530452518151537083256759192928934005389799589115993717466418118656 E2Step4.result E1Step4.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E1Step4.charge x +
  Atom.eval x 3 4 (.edge 3) * (E2Step4.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 14 1129060389749039376802017817049444838648724200502303245863604880876147115807188334360172212450036749656087281172930820571136 result
      (((1099511627776:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=12) (K:=1099511627776) (L:=4294967296)
    test (by decide) (by decide) (E1Step4.value x) (E2Step4.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E1Step3
end
end D4.Quartet.CertMass
