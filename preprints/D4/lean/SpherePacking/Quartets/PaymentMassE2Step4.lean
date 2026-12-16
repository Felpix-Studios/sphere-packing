import PaymentPass
import PaymentMassE2Step5
import PaymentMassE3Step5

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E2Step4

def factor : Plan := formPlan% "+ x4 x4 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 4) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 10 2393671876430964612145951686083724538658594160680775885077858824307927597618455544643416674984258625179002650411139072 E3Step5.result E2Step5.result 2 "+ x4 x4 -196 x6 x6 196"
theorem pass : Plan.update 512 10 2393671876430964612145951686083724538658594160680775885077858824307927597618455544643416674984258625179002650411139072 E3Step5.result E2Step5.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E2Step5.charge x +
  Atom.eval x 3 4 (.edge 4) * (E3Step5.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 12 1551099375927265068670576692582253501050769016121142773530452518151537083256759192928934005389799589115993717466418118656 result
      (((4294967296:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=10) (K:=4294967296) (L:=16777216)
    test (by decide) (by decide) (E2Step5.value x) (E3Step5.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E2Step4
end
end D4.Quartet.CertMass
