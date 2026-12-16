import PaymentPass
import PaymentMassE5Base
import PaymentMassE6Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E5Step5

def factor : Plan := formPlan% "+ x5 x5 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 4 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 E6Base.raw E5Base.raw 2 "+ x5 x5 -196 x6 x6 196"
theorem pass : Plan.update 512 4 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 E6Base.raw E5Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price E5.members +
  Atom.eval x 3 4 (.edge 5) * ((x.image 1 8 7).price E6.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 6 36524534247298654360137202241267769449746615000622190629239789189268914758582390512747446822879922869552652746752 result
      (((256:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=4) (K:=256) (L:=1)
    test (by decide) (by decide) (E5Base.value (x.image 1 8 7)) (E6Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E5Step5
end
end D4.Quartet.CertMass
