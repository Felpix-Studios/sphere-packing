import PaymentPass
import PaymentMassD0Base
import PaymentMassD1Base

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

namespace D0Step0

def factor : Plan := formPlan% "+ + x3 x3 x2 x2 2401 x4 + x3 x2 x1 -4802 x4 x1 x1 2401 + x5 + x3 x2 x0 -4802 + x4 x1 x0 -4802 x5 x0 x0 2401 x6 + + x3 + x1 x0 5488 + x2 + x0 686 + x1 686 x2 -686 x3 x2 -686 x4 + + x1 + x0 686 x1 -686 x2 + x0 5488 x1 686 + x3 + x1 686 x2 686 x4 x1 -686 + x5 + + x0 x0 -686 + x1 x0 686 x2 + x0 686 x1 5488 + x3 + x0 686 x2 686 + x4 + x0 686 + x1 686 x3 5488 x5 x0 -686 x6 + + x0 x0 -3087 + x1 + x0 -882 x1 -3087 x2 + x0 -882 + x1 -882 x2 -3087 + + x3 + x0 -882 + x1 -882 x3 -3087 x4 + + x0 -882 x2 -882 + x3 -882 x4 -3087 + x5 + + x1 -882 x2 -882 + x3 -882 + x4 -882 x5 -3087 x6 + + x0 1134 + x1 1134 x2 1134 + + x3 1134 x4 1134 + x5 1134 x6 3645"
theorem test : Atom.good 3 4 1 8 7 .det factor = true := by decide +kernel
theorem size : factor.mass = 95464 := by decide +kernel

def zeroWord : ℤ := sumWords% []

def result : ℤ := passWord% 512 12 3873374817130362884483878758004517811494558689243835269245989034810971433025261791944468029920206747153854757959121240064 D1Base.raw zeroWord 4 "+ + x3 x3 x2 x2 2401 x4 + x3 x2 x1 -4802 x4 x1 x1 2401 + x5 + x3 x2 x0 -4802 + x4 x1 x0 -4802 x5 x0 x0 2401 x6 + + x3 + x1 x0 5488 + x2 + x0 686 + x1 686 x2 -686 x3 x2 -686 x4 + + x1 + x0 686 x1 -686 x2 + x0 5488 x1 686 + x3 + x1 686 x2 686 x4 x1 -686 + x5 + + x0 x0 -686 + x1 x0 686 x2 + x0 686 x1 5488 + x3 + x0 686 x2 686 + x4 + x0 686 + x1 686 x3 5488 x5 x0 -686 x6 + + x0 x0 -3087 + x1 + x0 -882 x1 -3087 x2 + x0 -882 + x1 -882 x2 -3087 + + x3 + x0 -882 + x1 -882 x3 -3087 x4 + + x0 -882 x2 -882 + x3 -882 x4 -3087 + x5 + + x1 -882 x2 -882 + x3 -882 + x4 -882 x5 -3087 x6 + + x0 1134 + x1 1134 x2 1134 + + x3 1134 x4 1134 + x5 1134 x6 3645"
theorem pass : Plan.update 512 12 3873374817130362884483878758004517811494558689243835269245989034810971433025261791944468029920206747153854757959121240064 D1Base.raw D0Base.raw factor 4 = result := by
  decide +kernel

def charge (x : Point) : ℝ := 0 +
  Atom.eval x 3 4 .det * ((x.image 1 8 7).price Det.members)

theorem value (x : Point) :
    Rep 512 (x.image 1 8 7).list 16 369767853542532962404369001754143288356516550709973490143299097219194576882323591706186696008302616910295590613809550061469696 result
      (((281474976710656:ℕ):ℝ) * charge x) := by
  have u := Rep.update (x:=x) (s:=12) (K:=281474976710656) (L:=68719476736)
    test (by decide) (by decide) (D0Base.value (x.image 1 8 7)) (D1Base.value (x.image 1 8 7)) (by decide)
    (by rw [size]; decide) pass
  rw [size] at u
  exact u

#print axioms test
#print axioms pass
#print axioms value
end D0Step0
end
end D4.Quartet.CertMass
