import CountSeedMassOne00
import CountSeedMassOne10
import CountSeedMassOne20
import CountSeedMassOne21
import CountSeedMassOne30
import CountSeedMassOne31
import CountSeedMassOne32
import CountSeedMassOne40
import CountSeedMassOne41
import CountSeedMassOne42
import CountSeedMassEs10
import CountSeedMassEs11
import CountSeedMassEs12
import CountSeedMassEs2
import CountSeedMassEs3
import CountSeedMassEs4
import CountSeedMassEs5
import CountSeedMassEs6
import CountSeedMassEm1
import CountSeedMassEm2
import CountSeedMassEm3
import CountSeedMassEm4
import CountSeedMassDet4
import PaymentMassBound
import PaymentFourth
import SpinBankMass
import CountCosts

/-! The quartet inequality for the dispersion estimate (Mass).
    `good` combines the 23 checks from `CountSeedMass*`.
    `fourth` applies `fourth_of_account`. -/
namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section
open Formula Formula.Data

theorem good : account.Good := by
  constructor
  · exact (Orbit.cons Cache.MassOne00.good (Orbit.cons Cache.MassOne10.good (Orbit.cons Cache.MassOne20.good (Orbit.cons Cache.MassOne21.good (Orbit.cons Cache.MassOne30.good (Orbit.cons Cache.MassOne31.good (Orbit.cons Cache.MassOne32.good (Orbit.cons Cache.MassOne40.good (Orbit.cons Cache.MassOne41.good (Orbit.cons Cache.MassOne42.good Orbit.nil))))))))))
  · exact (Orbit.cons Cache.MassEs10.good (Orbit.cons Cache.MassEs11.good (Orbit.cons Cache.MassEs12.good Orbit.nil)))
  · exact (Orbit.cons Cache.MassEs2.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEs3.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEs4.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEs5.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEs6.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEm1.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEm2.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEm3.good Orbit.nil)
  · exact (Orbit.cons Cache.MassEm4.good Orbit.nil)
  · exact (Orbit.cons Cache.MassDet4.good Orbit.nil)

theorem fourth : D4.Tuple.Fourth Kernel.SpinMass.bank Spin.Sparse.table14
    (3/4) (face faceMass) Costs.m6 :=
  fourth_of_account (c:=3) (d:=4) (l:=1) (r:=8) (m:=7) (f:=faceMass)
    (A:=166683656061110224702797909852577915071001104127787482333100307507617951623830121321) (B:=1283130289607787216292481378239134881233255712126495044328945476855746569393491485602611200) (p:=Kernel.SpinLiteral.Mass.pair)
    Kernel.SpinMass.poly_eq good paid (by norm_num) (by norm_num [Costs.m6])

#print axioms good
#print axioms fourth
end
end D4.Quartet.CertMass
