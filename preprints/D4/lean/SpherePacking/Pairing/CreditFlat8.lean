import CreditGramPositive
import CreditSet8
import CreditDataG8
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 512
namespace D4.Pin.Charge.Quartet.G8
open D4.Seed
noncomputable section
def p0 : Plan := (.keep 1 (.add (.add (.mul 1 (.mul 0 (.term 0 (1)))) (.mul 2 (.mul 0 (.term 0 (-1))))) (.add (.mul 3 (.add (.mul 0 (.term 0 (1))) (.mul 1 (.term 0 (-2))))) (.add (.mul 4 (.add (.mul 0 (.term 0 (-1))) (.mul 2 (.term 0 (2))))) (.mul 5 (.keep 1 (.add (.add (.mul 1 (.term 0 (1))) (.mul 2 (.term 0 (-1)))) (.add (.mul 3 (.term 0 (1))) (.mul 4 (.term 0 (-1)))))))))))
def y0 := Direct.value 256 2 1 M0 p0
theorem part0 : Nonnegative 256 4 925596313493178398712170165188509659052788924418888673133592576 y0 :=
  (Direct.positive (p:=p0) (d:=2) (w:=256) M0_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p1 : Plan := (.keep 1 (.add (.add (.mul 1 (.mul 0 (.term 0 (3)))) (.mul 2 (.add (.mul 0 (.term 0 (-1))) (.mul 1 (.term 0 (-2)))))) (.add (.mul 3 (.mul 0 (.term 0 (-3)))) (.add (.mul 4 (.add (.mul 0 (.term 0 (1))) (.mul 3 (.term 0 (2))))) (.mul 5 (.keep 1 (.add (.add (.mul 1 (.term 0 (-1))) (.mul 2 (.term 0 (3)))) (.add (.mul 3 (.term 0 (1))) (.mul 4 (.term 0 (-3)))))))))))
def y1 := Direct.value 256 2 1 M0 p1
theorem part1 : Nonnegative 256 4 2571100870814384440867139347745860164035524790052468536482201600 y1 :=
  (Direct.positive (p:=p1) (d:=2) (w:=256) M0_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p2 : Plan := (.keep 1 (.add (.mul 2 (.add (.mul 0 (.term 0 (1))) (.mul 1 (.term 0 (-1))))) (.add (.mul 4 (.add (.mul 0 (.term 0 (-1))) (.mul 3 (.term 0 (1))))) (.mul 5 (.add (.mul 1 (.term 0 (1))) (.mul 3 (.term 0 (-1))))))))
def y2 := Direct.value 256 2 1 M0 p2
theorem part2 : Nonnegative 256 4 231399078373294599678042541297127414763197231104722168283398144 y2 :=
  (Direct.positive (p:=p2) (d:=2) (w:=256) M0_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p3 : Plan := (.keep 15 (.add (.add (.mul 0 (.mul 0 (.term 1 (6)))) (.add (.mul 1 (.add (.mul 0 (.term 2 (9))) (.mul 1 (.term 1 (6))))) (.mul 2 (.keep 14 (.add (.mul 0 (.add (.term 2 (-3)) (.term 3 (2)))) (.add (.mul 1 (.add (.term 2 (-3)) (.term 3 (2)))) (.mul 2 (.term 1 (-6))))))))) (.add (.add (.mul 3 (.add (.mul 0 (.term 2 (9))) (.add (.mul 1 (.term 2 (9))) (.mul 3 (.term 1 (6)))))) (.mul 4 (.keep 14 (.add (.add (.mul 0 (.add (.term 2 (-3)) (.term 3 (2)))) (.mul 2 (.add (.term 2 (-3)) (.term 3 (-4))))) (.add (.mul 3 (.add (.term 2 (-3)) (.term 3 (2)))) (.mul 4 (.term 1 (-6)))))))) (.add (.mul 5 (.keep 14 (.add (.add (.mul 1 (.add (.term 2 (-3)) (.term 3 (2)))) (.mul 2 (.add (.term 2 (-3)) (.term 3 (-4))))) (.add (.mul 3 (.add (.term 2 (-3)) (.term 3 (2)))) (.add (.mul 4 (.add (.term 2 (-3)) (.term 3 (-4)))) (.mul 5 (.term 1 (-6)))))))) (.mul 6 (.keep 1 (.add (.add (.mul 0 (.term 0 (6))) (.add (.mul 1 (.term 0 (6))) (.mul 2 (.term 0 (-6))))) (.add (.mul 3 (.term 0 (6))) (.add (.mul 4 (.term 0 (-6))) (.mul 5 (.term 0 (-6))))))))))))
def y3 := Direct.value 256 2 4 M1 p3
theorem part3 : Nonnegative 256 4 578497695933236499195106353242818536907993077761805420708495360000 y3 :=
  (Direct.positive (p:=p3) (d:=2) (w:=256) M1_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p4 : Plan := (.keep 15 (.add (.add (.mul 0 (.mul 0 (.term 1 (6)))) (.add (.mul 1 (.add (.mul 0 (.term 3 (6))) (.mul 1 (.term 1 (6))))) (.mul 2 (.keep 14 (.add (.mul 0 (.add (.term 2 (6)) (.term 3 (5)))) (.add (.mul 1 (.add (.term 2 (6)) (.term 3 (5)))) (.mul 2 (.term 1 (12))))))))) (.add (.add (.mul 3 (.add (.mul 0 (.term 3 (-3))) (.add (.mul 1 (.term 3 (-3))) (.mul 3 (.term 1 (-12)))))) (.mul 4 (.keep 14 (.add (.add (.mul 0 (.add (.term 2 (6)) (.term 3 (-4)))) (.mul 2 (.add (.term 2 (6)) (.term 3 (-1))))) (.add (.mul 3 (.add (.term 2 (-12)) (.term 3 (-1)))) (.mul 4 (.term 1 (-6)))))))) (.add (.mul 5 (.keep 14 (.add (.add (.mul 1 (.add (.term 2 (6)) (.term 3 (-4)))) (.mul 2 (.add (.term 2 (6)) (.term 3 (-1))))) (.add (.mul 3 (.add (.term 2 (-12)) (.term 3 (-1)))) (.add (.mul 4 (.add (.term 2 (-12)) (.term 3 (2)))) (.mul 5 (.term 1 (-6)))))))) (.mul 6 (.keep 1 (.add (.add (.mul 0 (.term 0 (6))) (.add (.mul 1 (.term 0 (6))) (.mul 2 (.term 0 (12))))) (.add (.mul 3 (.term 0 (-12))) (.add (.mul 4 (.term 0 (-6))) (.mul 5 (.term 0 (-6))))))))))))
def y4 := Direct.value 256 2 4 M1 p4
theorem part4 : Nonnegative 256 4 1069989338398114228911268710957917165865023996628235306142433017856 y4 :=
  (Direct.positive (p:=p4) (d:=2) (w:=256) M1_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p5 : Plan := (.keep 15 (.add (.add (.mul 0 (.mul 0 (.term 1 (6)))) (.add (.mul 1 (.mul 1 (.term 1 (-6)))) (.mul 2 (.keep 12 (.add (.mul 0 (.add (.term 2 (6)) (.term 3 (-1)))) (.mul 1 (.add (.term 2 (-6)) (.term 3 (1))))))))) (.add (.add (.mul 3 (.add (.mul 0 (.term 3 (3))) (.mul 1 (.term 3 (-3))))) (.mul 4 (.keep 14 (.add (.add (.mul 0 (.add (.term 2 (6)) (.term 3 (2)))) (.mul 2 (.add (.term 2 (6)) (.term 3 (-1))))) (.add (.mul 3 (.term 3 (3))) (.mul 4 (.term 1 (6)))))))) (.add (.mul 5 (.keep 14 (.add (.add (.mul 1 (.add (.term 2 (-6)) (.term 3 (-2)))) (.mul 2 (.add (.term 2 (-6)) (.term 3 (1))))) (.add (.mul 3 (.term 3 (-3))) (.mul 5 (.term 1 (-6))))))) (.mul 6 (.keep 1 (.add (.add (.mul 0 (.term 0 (6))) (.mul 1 (.term 0 (-6)))) (.add (.mul 4 (.term 0 (6))) (.mul 5 (.term 0 (-6)))))))))))
def y5 := Direct.value 256 2 4 M1 p5
theorem part5 : Nonnegative 256 4 278090270187283821124189791852192235342082361292074996905914925056 y5 :=
  (Direct.positive (p:=p5) (d:=2) (w:=256) M1_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p6 : Plan := (.keep 15 (.add (.add (.mul 0 (.mul 0 (.term 1 (8)))) (.add (.mul 1 (.add (.mul 0 (.term 2 (1))) (.mul 1 (.term 1 (-4))))) (.mul 2 (.add (.mul 0 (.term 2 (1))) (.add (.mul 1 (.term 2 (-2))) (.mul 2 (.term 1 (-4)))))))) (.add (.add (.mul 3 (.keep 14 (.add (.add (.mul 0 (.term 2 (1))) (.mul 1 (.term 2 (-2)))) (.add (.mul 2 (.term 3 (4))) (.mul 3 (.term 1 (-4))))))) (.mul 4 (.keep 14 (.add (.add (.mul 0 (.term 2 (1))) (.mul 1 (.term 3 (4)))) (.add (.mul 2 (.term 2 (-2))) (.add (.mul 3 (.term 2 (-2))) (.mul 4 (.term 1 (-4))))))))) (.add (.mul 5 (.keep 14 (.add (.add (.mul 0 (.term 3 (-8))) (.add (.mul 1 (.term 2 (1))) (.mul 2 (.term 2 (1))))) (.add (.mul 3 (.term 2 (1))) (.add (.mul 4 (.term 2 (1))) (.mul 5 (.term 1 (8)))))))) (.mul 6 (.keep 1 (.add (.add (.mul 0 (.term 0 (8))) (.add (.mul 1 (.term 0 (-4))) (.mul 2 (.term 0 (-4))))) (.add (.mul 3 (.term 0 (-4))) (.add (.mul 4 (.term 0 (-4))) (.mul 5 (.term 0 (8))))))))))))
def y6 := Direct.value 256 2 4 M2 p6
theorem part6 : Nonnegative 256 4 236952656254253670070315562288258472717513964651235500322199699456 y6 :=
  (Direct.positive (p:=p6) (d:=2) (w:=256) M2_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p7 : Plan := (.keep 15 (.add (.add (.mul 1 (.add (.mul 0 (.term 2 (1))) (.mul 1 (.term 1 (4))))) (.add (.mul 2 (.add (.mul 0 (.term 2 (-1))) (.mul 2 (.term 1 (-4))))) (.mul 3 (.add (.mul 0 (.term 2 (-1))) (.add (.mul 2 (.term 3 (4))) (.mul 3 (.term 1 (-4)))))))) (.add (.mul 4 (.add (.mul 0 (.term 2 (1))) (.add (.mul 1 (.term 3 (-4))) (.mul 4 (.term 1 (4)))))) (.add (.mul 5 (.keep 4 (.add (.add (.mul 1 (.term 2 (1))) (.mul 2 (.term 2 (-1)))) (.add (.mul 3 (.term 2 (-1))) (.mul 4 (.term 2 (1))))))) (.mul 6 (.keep 1 (.add (.add (.mul 1 (.term 0 (4))) (.mul 2 (.term 0 (-4)))) (.add (.mul 3 (.term 0 (-4))) (.mul 4 (.term 0 (4)))))))))))
def y7 := Direct.value 256 2 4 M2 p7
theorem part7 : Nonnegative 256 4 59238164063563417517578890572064618179378491162808875080549924864 y7 :=
  (Direct.positive (p:=p7) (d:=2) (w:=256) M2_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def p8 : Plan := (.keep 31 (.add (.add (.mul 0 (.mul 0 (.term 2 (2)))) (.add (.mul 1 (.add (.mul 0 (.term 3 (1))) (.mul 1 (.term 2 (2))))) (.mul 2 (.add (.mul 0 (.term 3 (1))) (.add (.mul 1 (.term 3 (1))) (.mul 2 (.term 2 (2)))))))) (.add (.add (.mul 3 (.keep 28 (.add (.add (.mul 0 (.term 3 (1))) (.mul 1 (.term 3 (1)))) (.add (.mul 2 (.term 4 (4))) (.mul 3 (.term 2 (2))))))) (.mul 4 (.keep 28 (.add (.add (.mul 0 (.term 3 (1))) (.mul 1 (.term 4 (4)))) (.add (.mul 2 (.term 3 (1))) (.add (.mul 3 (.term 3 (1))) (.mul 4 (.term 2 (2))))))))) (.add (.mul 5 (.keep 28 (.add (.add (.mul 0 (.term 4 (4))) (.add (.mul 1 (.term 3 (1))) (.mul 2 (.term 3 (1))))) (.add (.mul 3 (.term 3 (1))) (.add (.mul 4 (.term 3 (1))) (.mul 5 (.term 2 (2)))))))) (.mul 6 (.keep 3 (.add (.add (.mul 0 (.term 1 (2))) (.add (.mul 1 (.term 1 (2))) (.mul 2 (.term 1 (2))))) (.add (.add (.mul 3 (.term 1 (2))) (.mul 4 (.term 1 (2)))) (.add (.mul 5 (.term 1 (2))) (.mul 6 (.term 0 (12))))))))))))
def y8 := Direct.value 256 2 5 M3 p8
theorem part8 : Nonnegative 256 4 115699539186647299839021270648563707381598615552361084141699072000 y8 :=
  (Direct.positive (p:=p8) (d:=2) (w:=256) M3_psd (by decide) (by decide +kernel)).weaken (by decide +kernel)
def totalWord : ℤ := ((((↑(81:ℕ)*y0) + (↑(27:ℕ)*y1)) + ((↑(216:ℕ)*y2) + (↑(16:ℕ)*y3))) + (((↑(8:ℕ)*y4) + (↑(24:ℕ)*y5)) + ((↑(36:ℕ)*y6) + ((↑(108:ℕ)*y7) + (↑(144:ℕ)*y8)))))
theorem nonneg : Nonnegative 256 4 ((((81*925596313493178398712170165188509659052788924418888673133592576) + (27*2571100870814384440867139347745860164035524790052468536482201600)) + ((216*231399078373294599678042541297127414763197231104722168283398144) + (16*578497695933236499195106353242818536907993077761805420708495360000))) + (((8*1069989338398114228911268710957917165865023996628235306142433017856) + (24*278090270187283821124189791852192235342082361292074996905914925056)) + ((36*236952656254253670070315562288258472717513964651235500322199699456) + ((108*59238164063563417517578890572064618179378491162808875080549924864) + (144*115699539186647299839021270648563707381598615552361084141699072000))))) totalWord :=
  (Nonnegative.add (Nonnegative.add (Nonnegative.add (Nonnegative.scale part0 81) (Nonnegative.scale part1 27)) (Nonnegative.add (Nonnegative.scale part2 216) (Nonnegative.scale part3 16))) (Nonnegative.add (Nonnegative.add (Nonnegative.scale part4 8) (Nonnegative.scale part5 24)) (Nonnegative.add (Nonnegative.scale part6 36) (Nonnegative.add (Nonnegative.scale part7 108) (Nonnegative.scale part8 144)))))
theorem total_eq : totalWord = word := by decide +kernel
theorem pos (x y z u v r : ℝ) : 0 ≤ Six.Frac.atR x y z u v r coeff :=
  nonnegative_eval (p:=coeff) packed nonneg total_eq (by decide) (by decide) (by decide) x y z u v r
#print axioms pos
end
end D4.Pin.Charge.Quartet.G8
