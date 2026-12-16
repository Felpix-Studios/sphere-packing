import PaymentPass
import PaymentMassM1Step3
import PaymentMassM2Step3

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M1Step2

def factor : Plan := formPlan% "+ x5 x2 x1 686 x6 + + x1 x1 -392 x2 + x1 -98 x2 -392 + x5 + x1 -98 + x2 -98 x5 -392 x6 + + x1 126 x2 126 + x5 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 1 2 5) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 10 417503657656995901733308708901121731878624917309851872893580116911387667890784443638545565236760566129987030185291022336 M2Step3.result M1Step3.result 3 "+ x5 x2 x1 686 x6 + + x1 x1 -392 x2 + x1 -98 x2 -392 + x5 + x1 -98 + x2 -98 x5 -392 x6 + + x1 126 x2 126 + x5 126 x6 486"
theorem pass : Plan.update 512 10 417503657656995901733308708901121731878624917309851872893580116911387667890784443638545565236760566129987030185291022336 M2Step3.result M1Step3.result factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := M1Step3.charge x +
  Atom.eval x 3 4 (.minor 1 2 5) * (M2Step3.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 13 1474622918844509524922046359838761956995303207938396815060124972931021242990250654931342936416238319571114190614447890890752 result
      (((549755813888:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=10) (K:=549755813888) (L:=1073741824)
    test (by decide) (by decide) (M1Step3.value x) (M2Step3.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M1Step2
end
end D4.Quartet.CertMass
