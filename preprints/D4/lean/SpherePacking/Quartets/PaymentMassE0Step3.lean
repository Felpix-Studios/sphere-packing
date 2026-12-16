import PaymentPass
import PaymentMassE0Step4
import PaymentMassE1Step4

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E0Step3

def factor : Plan := formPlan% "+ x3 x3 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 3) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 14 521029434385551469883151753557201466236822746182815278639667493760744579170538730732030082337235310722617743926094918057984 E1Step4.result E0Step4.result 2 "+ x3 x3 -196 x6 x6 196"
theorem pass : Plan.update 512 14 521029434385551469883151753557201466236822746182815278639667493760744579170538730732030082337235310722617743926094918057984 E1Step4.result E0Step4.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E0Step4.charge x +
  Atom.eval x 3 4 (.edge 3) * (E1Step4.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 545859703650765661154135658335389427667408614660212884633168906468400311541947171449290094643038796075247529851991864767414272 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=14) (K:=281474976710656) (L:=1099511627776)
    test (by decide) (by decide) (E0Step4.value x) (E1Step4.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E0Step3
end
end D4.Quartet.CertMass
