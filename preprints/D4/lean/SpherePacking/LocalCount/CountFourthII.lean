import CountSeedIIOne00
import CountSeedIIOne10
import CountSeedIIOne20
import CountSeedIIOne21
import CountSeedIIOne30
import CountSeedIIOne31
import CountSeedIIOne32
import CountSeedIIOne40
import CountSeedIIOne41
import CountSeedIIOne42
import CountSeedIIEs10
import CountSeedIIEs11
import CountSeedIIEs12
import CountSeedIIEs2
import CountSeedIIEs3
import CountSeedIIEs4
import CountSeedIIEs5
import CountSeedIIEs6
import CountSeedIIEm1
import CountSeedIIEm2
import CountSeedIIEm3
import CountSeedIIEm4
import CountSeedIIDet4
import PaymentIIBound
import PaymentFourth
import SpinBankII
import CountCosts

/-! The quartet inequality for the marked estimate (II).
    `good` combines the 23 checks from `CountSeedII*`.
    `fourth` applies `fourth_of_account`. -/
namespace D4.Quartet.CertII
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section
open Formula Formula.Data

theorem good : account.Good := by
  constructor
  · exact (Orbit.cons Cache.IIOne00.good (Orbit.cons Cache.IIOne10.good (Orbit.cons Cache.IIOne20.good (Orbit.cons Cache.IIOne21.good (Orbit.cons Cache.IIOne30.good (Orbit.cons Cache.IIOne31.good (Orbit.cons Cache.IIOne32.good (Orbit.cons Cache.IIOne40.good (Orbit.cons Cache.IIOne41.good (Orbit.cons Cache.IIOne42.good Orbit.nil))))))))))
  · exact (Orbit.cons Cache.IIEs10.good (Orbit.cons Cache.IIEs11.good (Orbit.cons Cache.IIEs12.good Orbit.nil)))
  · exact (Orbit.cons Cache.IIEs2.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEs3.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEs4.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEs5.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEs6.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEm1.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEm2.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEm3.good Orbit.nil)
  · exact (Orbit.cons Cache.IIEm4.good Orbit.nil)
  · exact (Orbit.cons Cache.IIDet4.good Orbit.nil)

theorem fourth : D4.Tuple.Fourth Kernel.SpinII.bank Spin.Sparse.table14
    (0.514846) (face faceII) Costs.feeII :=
  fourth_of_account (c:=257423) (d:=500000) (l:=100000000) (r:=406465921) (m:=306465921) (f:=faceII)
    (A:=83224070060572382533329538545379992317357883811051797431012151179228572203890970336943487303735767310680799396913855437968839190870029820688112181647975070512430574774455357717203112924892210815210250309593594803829740844155627036542120909821887151276260066737481406091570018934818964652458162118006331) (B:=2177968241109009648405054450559241310440673352646651402703854911803154852339469770418734236082113795932176694314564985551250742828434007555826879861996705281029666312498945291309579797554825786423928990471057676697600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (p:=Kernel.SpinLiteral.II.pair)
    Kernel.SpinII.poly_eq good paid (by norm_num) (by norm_num [Costs.feeII])

#print axioms good
#print axioms fourth
end
end D4.Quartet.CertII
