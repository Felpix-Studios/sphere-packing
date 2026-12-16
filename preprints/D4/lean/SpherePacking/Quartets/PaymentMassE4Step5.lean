import PaymentPass
import PaymentMassE4Base
import PaymentMassE5Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E4Step5

def factor : Plan := formPlan% "+ x5 x5 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 6 14429445628562431352152968786673686696196193580492717285625595729093892250304154276640966646076018911428208492544 E5Base.raw E4Base.raw 2 "+ x5 x5 -196 x6 x6 196"
theorem pass : Plan.update 512 6 14429445628562431352152968786673686696196193580492717285625595729093892250304154276640966646076018911428208492544 E5Base.raw E4Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price E4.members +
  Atom.eval x 3 4 (.edge 5) * ((x.image 1 8 7).price E5.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 8 9350280767308455516195123773764548979135133440159280801085386032452842178197091971263346386657260254605479103168512 result
      (((65536:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=6) (K:=65536) (L:=256)
    test (by decide) (by decide) (E4Base.value (x.image 1 8 7)) (E5Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E4Step5
end
end D4.Quartet.CertMass
