import PaymentPass
import PaymentUE4Step5
import PaymentUE5Step5

namespace D4.Quartet.CertU
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E4Step4

def factor : Plan := formPlan% "+ x4 x4 -93921360734378241000 x6 + x4 -617088358685985777 x6 93304272375692255223"
theorem test : Atom.good 503 1000 100000000 406465921 306465921 (.edge 4) factor = true := by decide +kernel
theorem size : factor.mass = 187842721468756482000 := by decide +kernel

def result : ℤ := passWord% 896 6 19900080583331695664132371191261920252120872979669325587891498883567002621676647151059684561420743454497009243972415584890519552000 E5Step5.result E4Step5.result 2 "+ x4 x4 -93921360734378241000 x6 + x4 -617088358685985777 x6 93304272375692255223"
theorem pass : Plan.update 896 6 19900080583331695664132371191261920252120872979669325587891498883567002621676647151059684561420743454497009243972415584890519552000 E5Step5.result E4Step5.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E4Step5.charge x +
  Atom.eval x 503 1000 (.edge 4) * (E5Step5.charge x)

theorem value (x : Point) :
    Rep 896 (x.image 100000000 406465921 306465921).list 8 7025868051953187115961730783564401149646380357022163967301993502945669829905582233029710178888801851867837387836342951714496918804387416921604096000000 result
      (((27295845857873686893736905254254081000000:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=6) (K:=27295845857873686893736905254254081000000) (L:=165214544934378241000)
    test (by decide) (by decide) (E4Step5.value x) (E5Step5.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E4Step4
end
end D4.Quartet.CertU
