import PaymentPass
import PaymentMassM0Step2
import PaymentMassM1Step2

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M0Step1

def factor : Plan := formPlan% "+ x4 x2 x0 686 x6 + + x0 x0 -392 x2 + x0 -98 x2 -392 + x4 + x0 -98 + x2 -98 x4 -392 x6 + + x0 126 x2 126 + x4 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 0 2 4) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 13 1474622918844509524922046359838761956995303207938396815060124972931021242990250654931342936416238319571114190614447890890752 M1Step2.result M0Step2.result 3 "+ x4 x2 x0 686 x6 + + x0 x0 -392 x2 + x0 -98 x2 -392 + x4 + x0 -98 + x2 -98 x4 -392 x6 + + x0 126 x2 126 + x4 126 x6 486"
theorem pass : Plan.update 512 13 1474622918844509524922046359838761956995303207938396815060124972931021242990250654931342936416238319571114190614447890890752 M1Step2.result M0Step2.result factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := M0Step2.charge x +
  Atom.eval x 3 4 (.minor 0 2 4) * (M1Step2.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 5192502806107841675649821775557720727151529218047274801529529833305781291251893840917698710371600577888833132161629390026833920 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=13) (K:=281474976710656) (L:=549755813888)
    test (by decide) (by decide) (M0Step2.value x) (M1Step2.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M0Step1
end
end D4.Quartet.CertMass
