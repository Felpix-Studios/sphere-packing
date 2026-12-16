import CountCosts

/-! Explicit singleton proof for jobs/s2tdl2/direct.json. The diagonal is
    the sum of the sixteen free Gram polynomials on the diagonal, written
    in degree 12. Its identification with the physical free sum is separate. -/
noncomputable section
namespace D4
namespace MassData
open SignCheck
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def γ : ℝ := 7857178247799639/590295810358705651712

def allowance (b : ℝ) :=
  (824269461337541/18014398509481984:ℝ)*b^9*(1-b)^0 +
  (16339929343504911/18014398509481984:ℝ)*b^8*(1-b)^1 +
  (23799654673541505/9007199254740992:ℝ)*b^7*(1-b)^2 +
  (61523860192119507/4503599627370496:ℝ)*b^6*(1-b)^3 +
  (404571929518052289/18014398509481984:ℝ)*b^5*(1-b)^4 +
  (520151793332801175/36028797018963968:ℝ)*b^4*(1-b)^5 +
  (60987677171407077/4503599627370496:ℝ)*b^3*(1-b)^6 +
  (10377608279482899/562949953421312:ℝ)*b^2*(1-b)^7 +
  (4494748994258031/562949953421312:ℝ)*b^1*(1-b)^8 +
  (-3347568392246135/18014398509481984:ℝ)*b^0*(1-b)^9

def diagonal (b : ℝ) :=
  (40154008400438009948157/18889465931478580854784:ℝ)*b^12*(1-b)^0 +
  (189391924321197228903/4611686018427387904:ℝ)*b^11*(1-b)^1 +
  (420709767443630106021/576460752303423488:ℝ)*b^10*(1-b)^2 +
  (-1746395900842723202775/288230376151711744:ℝ)*b^9*(1-b)^3 +
  (1429934429783411474445/18014398509481984:ℝ)*b^8*(1-b)^4 +
  (-109563732364286589762075/288230376151711744:ℝ)*b^7*(1-b)^5 +
  (1516614192649702416869575/1152921504606846976:ℝ)*b^6*(1-b)^6 +
  (-46687540461800202048651/18014398509481984:ℝ)*b^5*(1-b)^7 +
  (972175148248845250125/281474976710656:ℝ)*b^4*(1-b)^8 +
  (-97904473762860934295/35184372088832:ℝ)*b^3*(1-b)^9 +
  (12968159320354893783/8796093022208:ℝ)*b^2*(1-b)^10 +
  (-3609321844335500673/8796093022208:ℝ)*b^1*(1-b)^11 +
  (1357362230940279757/17592186044416:ℝ)*b^0*(1-b)^12

def margin : List ℤ := [4319529423205536691556382291, 0, 0, -1768429379727443341539003332558848, 75210870387505215192057730157248512, -406009121646322005632579918257717248, -11555867801279939398931969871542484992, 215640545442523479842539356758149693440, -1797165183805897784121062170509239648256, 9259704148441135789411289710192375103488, -32571711932031644148746678771019650433024, 81751365175325083588514671418549704065024, -149339601084554462898648912641362038358016, 199405505585617296734518472289461987180544, -192765204970894246924899503197553367711744, 131412937251342100954633908758110942527488, -59928868883341723304939961119875188916224, 16409155590677504087488957081880446894080, -2039867807740010806990171381053876338688]

theorem margin_ok0 :
    nonnegative (changeVar (0) (1) 64 margin) = true := by
  decide +kernel

theorem margin_ok1 :
    nonnegative (changeVar (2) (3) 128 margin) = true := by
  decide +kernel

theorem margin_ok2 :
    nonnegative (changeVar (3) (4) 128 margin) = true := by
  decide +kernel

theorem margin_ok3 :
    nonnegative (changeVar (1) (2) 32 margin) = true := by
  decide +kernel

theorem margin_ok4 :
    nonnegative (changeVar (1) (2) 16 margin) = true := by
  decide +kernel

theorem margin_ok5 :
    nonnegative (changeVar (2) (3) 16 margin) = true := by
  decide +kernel

theorem margin_ok6 :
    nonnegative (changeVar (3) (4) 16 margin) = true := by
  decide +kernel

theorem margin_ok7 :
    nonnegative (changeVar (2) (3) 8 margin) = true := by
  decide +kernel

theorem margin_ok8 :
    nonnegative (changeVar (3) (4) 8 margin) = true := by
  decide +kernel

theorem margin_ok9 :
    nonnegative (changeVar (8) (9) 16 margin) = true := by
  decide +kernel

theorem margin_ok10 :
    nonnegative (changeVar (9) (10) 16 margin) = true := by
  decide +kernel

theorem margin_ok11 :
    nonnegative (changeVar (5) (6) 8 margin) = true := by
  decide +kernel

theorem margin_ok12 :
    nonnegative (changeVar (12) (13) 16 margin) = true := by
  decide +kernel

theorem margin_ok13 :
    nonnegative (changeVar (13) (14) 16 margin) = true := by
  decide +kernel

theorem margin_ok14 :
    nonnegative (changeVar (14) (15) 16 margin) = true := by
  decide +kernel

theorem margin_ok15 :
    nonnegative (changeVar (15) (16) 16 margin) = true := by
  decide +kernel

theorem margin_sign {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ evalP margin x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [margin, evalP]
  clear hi
  by_cases h0 : 64 * x < (1:ℝ)
  · apply leaf margin (0) (1) 64 margin_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 128 * x < (3:ℝ)
  · apply leaf margin (2) (3) 128 margin_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 128 * x < (4:ℝ)
  · apply leaf margin (3) (4) 128 margin_ok2 <;> norm_num <;> linarith only [h1, h2]
  by_cases h3 : 32 * x < (2:ℝ)
  · apply leaf margin (1) (2) 32 margin_ok3 <;> norm_num <;> linarith only [h2, h3]
  by_cases h4 : 16 * x < (2:ℝ)
  · apply leaf margin (1) (2) 16 margin_ok4 <;> norm_num <;> linarith only [h3, h4]
  by_cases h5 : 16 * x < (3:ℝ)
  · apply leaf margin (2) (3) 16 margin_ok5 <;> norm_num <;> linarith only [h4, h5]
  by_cases h6 : 16 * x < (4:ℝ)
  · apply leaf margin (3) (4) 16 margin_ok6 <;> norm_num <;> linarith only [h5, h6]
  by_cases h7 : 8 * x < (3:ℝ)
  · apply leaf margin (2) (3) 8 margin_ok7 <;> norm_num <;> linarith only [h6, h7]
  by_cases h8 : 8 * x < (4:ℝ)
  · apply leaf margin (3) (4) 8 margin_ok8 <;> norm_num <;> linarith only [h7, h8]
  by_cases h9 : 16 * x < (9:ℝ)
  · apply leaf margin (8) (9) 16 margin_ok9 <;> norm_num <;> linarith only [h8, h9]
  by_cases h10 : 16 * x < (10:ℝ)
  · apply leaf margin (9) (10) 16 margin_ok10 <;> norm_num <;> linarith only [h9, h10]
  by_cases h11 : 8 * x < (6:ℝ)
  · apply leaf margin (5) (6) 8 margin_ok11 <;> norm_num <;> linarith only [h10, h11]
  by_cases h12 : 16 * x < (13:ℝ)
  · apply leaf margin (12) (13) 16 margin_ok12 <;> norm_num <;> linarith only [h11, h12]
  by_cases h13 : 16 * x < (14:ℝ)
  · apply leaf margin (13) (14) 16 margin_ok13 <;> norm_num <;> linarith only [h12, h13]
  by_cases h14 : 16 * x < (15:ℝ)
  · apply leaf margin (14) (15) 16 margin_ok14 <;> norm_num <;> linarith only [h13, h14]
  apply leaf margin (15) (16) 16 margin_ok15 <;> norm_num <;> linarith only [h14, h]

#print axioms margin_sign

lemma identity (b : ℝ) : evalP margin b =
    324518553658426726783156020576256 * (b^3*((24-b^3)*allowance b + Costs.m0/24 - (1-b^3)) -
      (b^3)^2 * diagonal b/2 - γ*(78*b^3/24-1) + Costs.m1) := by
  simp only [margin,evalP,allowance,diagonal,γ,Costs.m0,Costs.m1]
  push_cast
  ring

theorem singleton {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1) :
    (b^3)^2 * diagonal b/2 + b^3*(1-b^3) + γ*(78*b^3/24 - 1) ≤
      b^3*((24-b^3)*allowance b) + b^3*(Costs.m0/24) + Costs.m1 := by
  have g := margin_sign lo hi
  rw [identity] at g
  linarith only [g]

#print axioms identity
#print axioms singleton
end MassData
end D4
