import PaymentPass
import PaymentIIE5Base
import PaymentIIE6Base

namespace D4.Quartet.CertII
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E5Step5

def factor : Plan := formPlan% "+ x5 x5 -46960680367189120500000 x6 + x5 429271805295029432943 x6 47389952172484149932943"
theorem test : Atom.good 257423 500000 100000000 406465921 306465921 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 94779904344968299865886 := by decide +kernel

def result : ℤ := passWord% 896 4 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 E6Base.raw E5Base.raw 2 "+ x5 x5 -46960680367189120500000 x6 + x5 429271805295029432943 x6 47389952172484149932943"
theorem pass : Plan.update 896 4 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 E6Base.raw E5Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 100000000 406465921 306465921).price E5.members +
  Atom.eval x 257423 500000 (.edge 5) * ((x.image 100000000 406465921 306465921).price E6.members)

theorem value (x : Point) :
    Rep 896 (x.image 100000000 406465921 306465921).list 6 9998432121153187407247466219640828317915178233378299728677648060847155684383047870710655670902718770574427329978553889443147535089664 result
      (((82607272467189120500000:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=4) (K:=82607272467189120500000) (L:=1)
    test (by decide) (by decide) (E5Base.value (x.image 100000000 406465921 306465921)) (E6Base.value (x.image 100000000 406465921 306465921)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E5Step5
end
end D4.Quartet.CertII
