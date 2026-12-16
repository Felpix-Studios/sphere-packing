import PaymentPass
import PaymentMassE1Base
import PaymentMassE2Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E1Step5

def factor : Plan := formPlan% "+ x5 x5 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 12 242085926070647680280242422375282363218409918077739704327874314675685714564078861996529251870012921697115922372445077504 E2Base.raw E1Base.raw 2 "+ x5 x5 -196 x6 x6 196"
theorem pass : Plan.update 512 12 242085926070647680280242422375282363218409918077739704327874314675685714564078861996529251870012921697115922372445077504 E2Base.raw E1Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price E1.members +
  Atom.eval x 3 4 (.edge 5) * ((x.image 1 8 7).price E2.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 14 280819674241951309125081209955327541333355504970178057020334205023795428894331479915973932169214989168654469952036289904640 result
      (((1099511627776:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=12) (K:=1099511627776) (L:=4294967296)
    test (by decide) (by decide) (E1Base.value (x.image 1 8 7)) (E2Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E1Step5
end
end D4.Quartet.CertMass
