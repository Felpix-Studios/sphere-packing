import PaymentPortfolio
import PaymentUE0Step0
import PaymentUM0Step0
import PaymentUD0Step0

namespace D4.Quartet.CertU
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

def account : Account :=
  ⟨One.members,E1.members,E2.members,E3.members,E4.members,E5.members,E6.members,
   M1.members,M2.members,M3.members,M4.members,Det.members⟩

def gross : ℤ := sumWords% [E0Step0.result, M0Step0.result, D0Step0.result]

theorem grossOK : E0Step0.result + M0Step0.result + D0Step0.result = gross := by decide +kernel

theorem grossPacked (x : Point) :
    Rep 896 (x.image 100000000 406465921 306465921).list 16 2303872801577907820477922025637566520146267385150165308710715207632684121837484313106192230151812133291133510245502985933427404792387171476835827554209493839513312133860442186941181321386986556662415741194911061377024000000000000000000 gross
      (((20337130291512201092501405926943301331664428436917318339600220123261167006760537445822762663636870013441000000000000000000:ℕ):ℝ) * account.total 503 1000 x (x.image 100000000 406465921 306465921)) := by
  have em := (E0Step0.value x).merge (M0Step0.value x) rfl
  have merged := em.merge (D0Step0.value x) grossOK
  exact merged

#print axioms grossOK
#print axioms grossPacked
end
end D4.Quartet.CertU
