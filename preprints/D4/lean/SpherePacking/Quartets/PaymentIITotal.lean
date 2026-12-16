import PaymentPortfolio
import PaymentIIE0Step0
import PaymentIIM0Step0
import PaymentIID0Step0

namespace D4.Quartet.CertII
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
    Rep 896 (x.image 100000000 406465921 306465921).list 16 36050629051537430707439024197748840913375516596534368455531131069410477952134503699755062404314183169931822573232328615078241345513633567904956389503313600507518067658042366538753141435980390091765742778203000444942836732668431191539698973590750756864 gross
      (((317767660804878142070334467608489083307256694326833099056253439425955734480633397590980666619326093960015625000000000000000000000000000000:ℕ):ℝ) * account.total 257423 500000 x (x.image 100000000 406465921 306465921)) := by
  have em := (E0Step0.value x).merge (M0Step0.value x) rfl
  have merged := em.merge (D0Step0.value x) grossOK
  exact merged

#print axioms grossOK
#print axioms grossPacked
end
end D4.Quartet.CertII
