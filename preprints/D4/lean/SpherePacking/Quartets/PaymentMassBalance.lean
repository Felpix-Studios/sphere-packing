import PaymentMassLiftPair
import PaymentMassLiftFaces
import PaymentMassLiftTarget
import PaymentMassTransformed
import PaymentMerge

namespace D4.Quartet.CertMass
open Seed Six Six.Frac
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
noncomputable section

theorem balance :
    ((83076749736557242056487941267521536:ℕ):ℤ) * liftPair +
    (-((3953950475689445548346128096379680415341312972785136435200:ℕ):ℤ)) * liftFaces +
    ((676350675:ℕ):ℤ) * paymentWord =
    ((2475880078570760549798248448:ℕ):ℤ) * liftTarget := by decide +kernel

theorem book (x : Point) :
    Rep 512 (x.list.map (Short.unit (((3:ℕ):ℝ)/(4:ℕ)))) 16 27656639571124778459360458570277642019084582267287904646615506345304787645214511119768888179903221505427969856554788959860035376421797888
      (((2475880078570760549798248448:ℕ):ℤ) * liftTarget)
      (((148916096355499263376919908784800399806378409738112124156448966501613939847877253727878639583221458313861603210035200:ℕ):ℝ) *
        (x.atP (Formula.kfour Kernel.SpinLiteral.Mass.pair) -
         x.atP (Formula.faces Formula.Data.faceMass) +
         account.total 3 4 x (x.image 1 8 7) / (24*(2:ℝ)^304))) := by
  have u := Rep.restoreWide (C:=83076749736557242056487941267521536) (D:=((2*4)^16*2029052025*2^191:ℕ)) (N:=148916096355499263376919908784800399806378409738112124156448966501613939847877253727878639583221458313861603210035200)
    (pairPacked x.x x.y x.z x.u x.v x.t) rfl (by decide) liftPairOK (by decide)
  have v := Rep.debit (C:=3953950475689445548346128096379680415341312972785136435200) (N:=148916096355499263376919908784800399806378409738112124156448966501613939847877253727878639583221458313861603210035200)
    (facePacked x.x x.y x.z x.u x.v x.t) rfl (by decide) liftFacesOK (by decide)
  have g := Rep.restore (C:=676350675) (N:=148916096355499263376919908784800399806378409738112124156448966501613939847877253727878639583221458313861603210035200) (paymentPacked x) (by decide)
  have hu : Short.unit (((3:ℕ):ℝ)/(4:ℕ)) = Short.unit ((3:ℝ)/4) := by norm_num
  rw [hu] at g ⊢
  exact Rep.three u v g balance

#print axioms balance
#print axioms book
end
end D4.Quartet.CertMass
