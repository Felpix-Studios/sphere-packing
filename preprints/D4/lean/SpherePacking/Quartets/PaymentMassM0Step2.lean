import PaymentPass
import PaymentMassM0Step3
import PaymentMassM1Step3

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M0Step2

def factor : Plan := formPlan% "+ x5 x2 x1 686 x6 + + x1 x1 -392 x2 + x1 -98 x2 -392 + x5 + x1 -98 + x2 -98 x5 -392 x6 + + x1 126 x2 126 + x5 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 1 2 5) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 13 213761872720381901687454058957374326721855957662644158921513019858630485960081635142935329401221409858553359454869003436032 M1Step3.result M0Step3.result 3 "+ x5 x2 x1 686 x6 + + x1 x1 -392 x2 + x1 -98 x2 -392 + x5 + x1 -98 + x2 -98 x5 -392 x6 + + x1 126 x2 126 + x5 126 x6 486"
theorem pass : Plan.update 512 13 213761872720381901687454058957374326721855957662644158921513019858630485960081635142935329401221409858553359454869003436032 M1Step3.result M0Step3.result factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := M0Step3.charge x +
  Atom.eval x 3 4 (.minor 1 2 5) * (M1Step3.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 739141591197422910385241768844659617025713530073316420047952415054097137421336863025043042394560852784068276505996759536762880 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=13) (K:=281474976710656) (L:=549755813888)
    test (by decide) (by decide) (M0Step3.value x) (M1Step3.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M0Step2
end
end D4.Quartet.CertMass
