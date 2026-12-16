import PaymentPass
import PaymentUE4Base
import PaymentUE5Base

namespace D4.Quartet.CertU
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E4Step5

def factor : Plan := formPlan% "+ x5 x5 -93921360734378241000 x6 + x5 -617088358685985777 x6 93304272375692255223"
theorem test : Atom.good 503 1000 100000000 406465921 306465921 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 187842721468756482000 := by decide +kernel

def result : ℤ := passWord% 896 6 9312321457727716782806875475954956883324157316850516915241514233452084622058587010951619313090127566746749834279721128830173184000 E5Base.raw E4Base.raw 2 "+ x5 x5 -93921360734378241000 x6 + x5 -617088358685985777 x6 93304272375692255223"
theorem pass : Plan.update 896 6 9312321457727716782806875475954956883324157316850516915241514233452084622058587010951619313090127566746749834279721128830173184000 E5Base.raw E4Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 100000000 406465921 306465921).price E4.members +
  Atom.eval x 503 1000 (.edge 5) * ((x.image 100000000 406465921 306465921).price E5.members)

theorem value (x : Point) :
    Rep 896 (x.image 100000000 406465921 306465921).list 8 3287782757732602391108130576202406723868902677676966711918879113995381057267911489795838937383777468490878861531866426579866004437754124573868032000000 result
      (((27295845857873686893736905254254081000000:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=6) (K:=27295845857873686893736905254254081000000) (L:=165214544934378241000)
    test (by decide) (by decide) (E4Base.value (x.image 100000000 406465921 306465921)) (E5Base.value (x.image 100000000 406465921 306465921)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E4Step5
end
end D4.Quartet.CertU
