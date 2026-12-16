import PaymentPortfolio
import PaymentMassE0Step0
import PaymentMassM0Step0
import PaymentMassD0Step0

namespace D4.Quartet.CertMass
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
    Rep 512 (x.image 1 8 7).list 16 40890927317055103400077235011917216841246718097498343023327885819779403661923674660399713737038356063008323595108390487336157184 gross
      (((281474976710656:ℕ):ℝ) * account.total 3 4 x (x.image 1 8 7)) := by
  have em := (E0Step0.value x).merge (M0Step0.value x) rfl
  have merged := em.merge (D0Step0.value x) grossOK
  exact merged

#print axioms grossOK
#print axioms grossPacked
end
end D4.Quartet.CertMass
