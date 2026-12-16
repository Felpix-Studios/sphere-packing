import PaymentPass
import PaymentMassE2Base
import PaymentMassE3Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E2Step5

def factor : Plan := formPlan% "+ x5 x5 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 5) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 10 945648148713467501094696962403446731321913742491170720030759041701897322515933054673942390117237975379359071767363584 E3Base.raw E2Base.raw 2 "+ x5 x5 -196 x6 x6 196"
theorem pass : Plan.update 512 10 945648148713467501094696962403446731321913742491170720030759041701897322515933054673942390117237975379359071767363584 E3Base.raw E2Base.raw factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := (x.image 1 8 7).price E2.members +
  Atom.eval x 3 4 (.edge 5) * ((x.image 1 8 7).price E3.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 12 612780000366326940709363631637433481896600105134278626579931859022829464990324619428714668795970208045824678505251602432 result
      (((4294967296:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=10) (K:=4294967296) (L:=16777216)
    test (by decide) (by decide) (E2Base.value (x.image 1 8 7)) (E3Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E2Step5
end
end D4.Quartet.CertMass
