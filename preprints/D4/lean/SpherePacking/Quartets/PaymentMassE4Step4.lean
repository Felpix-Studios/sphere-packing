import PaymentPass
import PaymentMassE4Step5
import PaymentMassE5Step5

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E4Step4

def factor : Plan := formPlan% "+ x4 x4 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 4) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 6 36524534247298654360137202241267769449746615000622190629239789189268914758582390512747446822879922869552652746752 E5Step5.result E4Step5.result 2 "+ x4 x4 -196 x6 x6 196"
theorem pass : Plan.update 512 6 36524534247298654360137202241267769449746615000622190629239789189268914758582390512747446822879922869552652746752 E5Step5.result E4Step5.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E4Step5.charge x +
  Atom.eval x 3 4 (.edge 4) * (E5Step5.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 8 23667898192249528025368907052341514603435806520403179527747383394646256763561389052260345541226190019470118979895296 result
      (((65536:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=6) (K:=65536) (L:=256)
    test (by decide) (by decide) (E4Step5.value x) (E5Step5.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E4Step4
end
end D4.Quartet.CertMass
