import PaymentPass
import PaymentMassM1Base
import PaymentMassM2Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M1Step3

def factor : Plan := formPlan% "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 3 4 5) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 10 60521481517661920070060605593820590804602479519434926081968578668921428641019715499132312967503230424278980593111269376 M2Base.raw M1Base.full 3 "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem pass : Plan.update 512 10 60521481517661920070060605593820590804602479519434926081968578668921428641019715499132312967503230424278980593111269376 M2Base.raw M1Base.full factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price M1.members +
  Atom.eval x 3 4 (.minor 3 4 5) * ((x.image 1 8 7).price M2.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 13 213761872720381901687454058957374326721855957662644158921513019858630485960081635142935329401221409858553359454869003436032 result
      (((549755813888:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=10) (K:=549755813888) (L:=1073741824)
    test (by decide) (by decide) (M1Base.total (x.image 1 8 7)) (M2Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M1Step3
end
end D4.Quartet.CertMass
