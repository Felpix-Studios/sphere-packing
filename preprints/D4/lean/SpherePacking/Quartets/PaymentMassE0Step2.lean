import PaymentPass
import PaymentMassE0Step3
import PaymentMassE1Step3

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace E0Step2

def factor : Plan := formPlan% "+ x2 x2 -196 x6 x6 196"
theorem test : Atom.good 3 4 1 8 7 (.edge 2) factor = true := by decide +kernel
theorem size : factor.mass = 392 := by decide +kernel

def result : ℤ := passWord% 512 14 1129060389749039376802017817049444838648724200502303245863604880876147115807188334360172212450036749656087281172930820571136 E1Step3.result E0Step3.result 2 "+ x2 x2 -196 x6 x6 196"
theorem pass : Plan.update 512 14 1129060389749039376802017817049444838648724200502303245863604880876147115807188334360172212450036749656087281172930820571136 E1Step3.result E0Step3.result factor 2 = result := by
  decide +kernel

def charge (x : Point) : ℝ := E0Step3.charge x +
  Atom.eval x 3 4 (.edge 2) * (E1Step3.charge x)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 988451376432389096860526642618771804417708501257115757011702019771849980938364998518477601923453201940433744071780746431299584 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=14) (K:=281474976710656) (L:=1099511627776)
    test (by decide) (by decide) (E0Step3.value x) (E1Step3.value x) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end E0Step2
end
end D4.Quartet.CertMass
