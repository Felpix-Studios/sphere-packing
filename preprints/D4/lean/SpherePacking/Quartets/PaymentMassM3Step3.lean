import PaymentPass
import PaymentMassM3Base
import PaymentMassM4Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace M3Step3

def factor : Plan := formPlan% "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem test : Atom.good 3 4 1 8 7 (.minor 3 4 5) factor = true := by decide +kernel
theorem size : factor.mass = 3020 := by decide +kernel

def result : ℤ := passWord% 512 4 230871130056998901634447500586778987139139097287883476570009531665502276004866468426255466337216302582851335880704 M4Base.raw M3Base.full 3 "+ x5 x4 x3 686 x6 + + x3 x3 -392 x4 + x3 -98 x4 -392 + x5 + x3 -98 + x4 -98 x5 -392 x6 + + x3 126 x4 126 + x5 126 x6 486"
theorem pass : Plan.update 512 4 230871130056998901634447500586778987139139097287883476570009531665502276004866468426255466337216302582851335880704 M4Base.raw M3Base.full factor 3 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price M3.members +
  Atom.eval x 3 4 (.minor 3 4 5) * ((x.image 1 8 7).price M4.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 7 815436831361320120572868572072503382575439291620804439245273665842554038849188366481534307103047980722630918330646528 result
      (((2097152:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=4) (K:=2097152) (L:=4096)
    test (by decide) (by decide) (M3Base.total (x.image 1 8 7)) (M4Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end M3Step3
end
end D4.Quartet.CertMass
