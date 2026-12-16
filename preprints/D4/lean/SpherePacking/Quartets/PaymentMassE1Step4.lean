import PaymentPass
import PaymentMassE1Step5
import PaymentMassE2Step5

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E1Step4

def factor : Plan := formPlan% "+ x4 x4 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 4) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 12 612780000366326940709363631637433481896600105134278626579931859022829464990324619428714668795970208045824678505251602432 E2Step5.result E1Step5.result 2 "+ x4 x4 -196 x6 x6 196"
theorem pass : Plan.update 512 12 612780000366326940709363631637433481896600105134278626579931859022829464990324619428714668795970208045824678505251602432 E2Step5.result E1Step5.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E1Step5.charge x +
  Atom.eval x 3 4 (.edge 4) * (E2Step5.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 14 521029434385551469883151753557201466236822746182815278639667493760744579170538730732030082337235310722617743926094918057984 result
      (((1099511627776:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=12) (K:=1099511627776) (L:=4294967296)
    test (by decide) (by decide) (E1Step5.value x) (E2Step5.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E1Step4
end
end D4.Quartet.CertMass
