import PaymentPass
import PaymentUE5Base
import PaymentUE6Base

namespace D4.Quartet.CertU
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E5Step5

def factor : Plan := formPlan% "+ x5 x5 -93921360734378241000 x6 + x5 -617088358685985777 x6 93304272375692255223"
theorem test : Atom.good 503 1000 100000000 406465921 306465921 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 187842721468756482000 := by decide +kernel

def result : ℤ := passWord% 896 4 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 E6Base.raw E5Base.raw 2 "+ x5 x5 -93921360734378241000 x6 + x5 -617088358685985777 x6 93304272375692255223"
theorem pass : Plan.update 896 4 56365021986571997469347534322944088657016381173799676896974983316773016602750602643128775961234448872766439424 E6Base.raw E5Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 100000000 406465921 306465921).price E5.members +
  Atom.eval x 503 1000 (.edge 5) * ((x.image 100000000 406465921 306465921).price E6.members)

theorem value (x : Point) :
    Rep 896 (x.image 100000000 406465921 306465921).list 6 19900080583331695664132371191261920252120872979669325587891498883567002621676647151059684561420743454497009243972415584890519552000 result
      (((165214544934378241000:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=4) (K:=165214544934378241000) (L:=1)
    test (by decide) (by decide) (E5Base.value (x.image 100000000 406465921 306465921)) (E6Base.value (x.image 100000000 406465921 306465921)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E5Step5
end
end D4.Quartet.CertU
