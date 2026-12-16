import CountSeedUOne00
import CountSeedUOne10
import CountSeedUOne20
import CountSeedUOne21
import CountSeedUOne30
import CountSeedUOne31
import CountSeedUOne32
import CountSeedUOne40
import CountSeedUOne41
import CountSeedUOne42
import CountSeedUEs10
import CountSeedUEs11
import CountSeedUEs12
import CountSeedUEs2
import CountSeedUEs3
import CountSeedUEs4
import CountSeedUEs5
import CountSeedUEs6
import CountSeedUEm1
import CountSeedUEm2
import CountSeedUEm3
import CountSeedUEm4
import CountSeedUDet4
import PaymentUBound
import PaymentFourth
import SpinBankU
import CountCosts

/-! The quartet inequality for the harmonic upper bound (U).
    `good` combines the 23 checks from `CountSeedU*`.
    `fourth` applies `fourth_of_account`. -/
namespace D4.Quartet.CertU
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section
open Formula Formula.Data

theorem good : account.Good := by
  constructor
  · exact (Orbit.cons Cache.UOne00.good (Orbit.cons Cache.UOne10.good (Orbit.cons Cache.UOne20.good (Orbit.cons Cache.UOne21.good (Orbit.cons Cache.UOne30.good (Orbit.cons Cache.UOne31.good (Orbit.cons Cache.UOne32.good (Orbit.cons Cache.UOne40.good (Orbit.cons Cache.UOne41.good (Orbit.cons Cache.UOne42.good Orbit.nil))))))))))
  · exact (Orbit.cons Cache.UEs10.good (Orbit.cons Cache.UEs11.good (Orbit.cons Cache.UEs12.good Orbit.nil)))
  · exact (Orbit.cons Cache.UEs2.good Orbit.nil)
  · exact (Orbit.cons Cache.UEs3.good Orbit.nil)
  · exact (Orbit.cons Cache.UEs4.good Orbit.nil)
  · exact (Orbit.cons Cache.UEs5.good Orbit.nil)
  · exact (Orbit.cons Cache.UEs6.good Orbit.nil)
  · exact (Orbit.cons Cache.UEm1.good Orbit.nil)
  · exact (Orbit.cons Cache.UEm2.good Orbit.nil)
  · exact (Orbit.cons Cache.UEm3.good Orbit.nil)
  · exact (Orbit.cons Cache.UEm4.good Orbit.nil)
  · exact (Orbit.cons Cache.UDet4.good Orbit.nil)

theorem fourth : D4.Tuple.Fourth Kernel.SpinU.bank Spin.Sparse.table14
    (0.503) (face faceU) 0.00000000004369 :=
  fourth_of_account (c:=503) (d:=1000) (l:=100000000) (r:=406465921) (m:=306465921) (f:=faceU)
    (A:=4369) (B:=100000000000000) (p:=Kernel.SpinLiteral.U.pair)
    Kernel.SpinU.poly_eq good paid (by norm_num) (by norm_num)

#print axioms good
#print axioms fourth
end
end D4.Quartet.CertU
