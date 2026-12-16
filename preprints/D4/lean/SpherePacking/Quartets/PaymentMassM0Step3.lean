import PaymentPass
import PaymentMassM0Base
import PaymentMassM1Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M0Step3

def factor : Plan := formPlan% "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 3 4 5) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def zeroWord : ℤ := sumWords% []

def result : ℤ := passWord% 512 13 30986998537042903075871030064036142491956469513950682153967912278487771464202094335555744239361653977230838063672969920512 M1Base.full zeroWord 3 "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem pass : Plan.update 512 13 30986998537042903075871030064036142491956469513950682153967912278487771464202094335555744239361653977230838063672969920512 M1Base.full M0Base.raw factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := 0 +
  Atom.eval x 3 4 (.minor 3 4 5) * ((x.image 1 8 7).price M1.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 93580735581869567289130510793389150325708537932131060104983095081033069821890324893378347602872195011237130952292369159946240 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=13) (K:=281474976710656) (L:=549755813888)
    test (by decide) (by decide) (M0Base.value (x.image 1 8 7)) (M1Base.total (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M0Step3
end
end D4.Quartet.CertMass
