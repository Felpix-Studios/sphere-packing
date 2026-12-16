import PaymentPass
import PaymentIIE4Step5
import PaymentIIE5Step5

namespace D4.Quartet.CertII
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E4Step4

def factor : Plan := formPlan% "+ x4 x4 -46960680367189120500000 x6 + x4 429271805295029432943 x6 47389952172484149932943"
theorem test : Atom.good 257423 500000 100000000 406465921 306465921 (.edge 4) factor = true := by decide +kernel
theorem size : factor.mass = 94779904344968299865886 := by decide +kernel

def result : ℤ := passWord% 896 6 9998432121153187407247466219640828317915178233378299728677648060847155684383047870710655670902718770574427329978553889443147535089664 E5Step5.result E4Step5.result 2 "+ x4 x4 -46960680367189120500000 x6 + x4 429271805295029432943 x6 47389952172484149932943"
theorem pass : Plan.update 896 6 9998432121153187407247466219640828317915178233378299728677648060847155684383047870710655670902718770574427329978553889443147535089664 E5Step5.result E4Step5.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E4Step5.charge x +
  Atom.eval x 257423 500000 (.edge 4) * (E5Step5.charge x)

theorem value (x : Point) :
    Rep 896 (x.image 100000000 406465921 306465921).list 8 1773593646519354616789576410384328863784598552936080571341084898562944349777635077416169177718854182845949670381326793395402054038561510919440461930696802304 result
      (((6823961464468421723434226313563520250000000000:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=6) (K:=6823961464468421723434226313563520250000000000) (L:=82607272467189120500000)
    test (by decide) (by decide) (E4Step5.value x) (E5Step5.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E4Step4
end
end D4.Quartet.CertII
