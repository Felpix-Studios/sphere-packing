import PaymentPass
import PaymentMassE0Step5
import PaymentMassE1Step5

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E0Step4

def factor : Plan := formPlan% "+ x4 x4 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 4) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 14 280819674241951309125081209955327541333355504970178057020334205023795428894331479915973932169214989168654469952036289904640 E1Step5.result E0Step5.result 2 "+ x4 x4 -196 x6 x6 196"
theorem pass : Plan.update 512 14 280819674241951309125081209955327541333355504970178057020334205023795428894331479915973932169214989168654469952036289904640 E1Step5.result E0Step5.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E0Step5.charge x +
  Atom.eval x 3 4 (.edge 4) * (E1Step5.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 341616165371629484959940170940966452902574098156549295406419248914188436507095989002334302366842554271981374232962656888684544 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=14) (K:=281474976710656) (L:=1099511627776)
    test (by decide) (by decide) (E0Step5.value x) (E1Step5.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E0Step4
end
end D4.Quartet.CertMass
