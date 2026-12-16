import CountCosts
import PriceII

/-! Direct quartet upper pair sign. No slack matrix or error charge
    is needed. Each of the two closed intervals includes t = 1/2. -/
noncomputable section
namespace D4
namespace EdgeU
open Short SignCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def price (t : ℝ) :=
  (4019120107091517/576460752303423488:ℝ)*T 0 (unit 0.503 t) +
  (-4538968101265081/288230376151711744:ℝ)*T 1 (unit 0.503 t) +
  (638702898181831/72057594037927936:ℝ)*T 2 (unit 0.503 t) +
  (-7153542984536095/2305843009213693952:ℝ)*T 3 (unit 0.503 t) +
  (7191044604741595/4611686018427387904:ℝ)*T 4 (unit 0.503 t) +
  (4699986078283673/2305843009213693952:ℝ)*T 5 (unit 0.503 t) +
  (-1570547896802969/2305843009213693952:ℝ)*T 6 (unit 0.503 t) +
  (-75124517514545/72057594037927936:ℝ)*T 7 (unit 0.503 t) +
  (-5906339881623355/4611686018427387904:ℝ)*T 8 (unit 0.503 t) +
  (-6197645663908337/4611686018427387904:ℝ)*T 9 (unit 0.503 t) +
  (-3011779864171447/2305843009213693952:ℝ)*T 10 (unit 0.503 t) +
  (-2488188567747421/2305843009213693952:ℝ)*T 11 (unit 0.503 t) +
  (-7653495105602829/9223372036854775808:ℝ)*T 12 (unit 0.503 t) +
  (-74412577510561/144115188075855872:ℝ)*T 13 (unit 0.503 t) +
  (-172723882130199/576460752303423488:ℝ)*T 14 (unit 0.503 t) +
  (-528998802522811/4611686018427387904:ℝ)*T 15 (unit 0.503 t) +
  (-54120936631581/1152921504606846976:ℝ)*T 16 (unit 0.503 t)

def toll (t : ℝ) :=
  2 * (Short.kernel t + Short.kernel 1/23) + Angular.lower/276

def left : List ℤ := [542427442400811461959398515301427814158195212426834903261549654841, -57216348171763237053097652852619175636642917133038407008411946400000, 10806767006113863109401593909745194208441598616670948565165041494400000, 550947006025665056623864917576210348744281994617041615700746800135200000, 8976312624358687829162032448224074264326336285849210902413216038899200000, 43401736822694796062334484741823197817972582375399305097224957437307200000, -34780964163377106859877651757445785283566740238464000000000000000000000000, -843824242681669980853214291713437656522829394176000000000000000000000000000, -1884757052345371893914460029028783866269086105600000000000000000000000000000, 2403089919324549747288244096141423446522265600000000000000000000000000000000, 15685611036170270639431454854375601327308800000000000000000000000000000000000, 18950014105515216369783933834958209024000000000000000000000000000000000000000, -14616376759102836254595661718487040000000000000000000000000000000000000000000, -62834190231205685811324061640294400000000000000000000000000000000000000000000, -70355537428144446604158645043200000000000000000000000000000000000000000000000, -36341307359923258420468121600000000000000000000000000000000000000000000000000, -7425411133076614309478400000000000000000000000000000000000000000000000000000]

theorem left_ok0 :
    nonnegative (changeVar (-32) (-29) 32 left) = true := by
  decide +kernel

theorem left_ok1 :
    nonnegative (changeVar (-29) (-26) 32 left) = true := by
  decide +kernel

theorem left_ok2 :
    nonnegative (changeVar (-52) (-49) 64 left) = true := by
  decide +kernel

theorem left_ok3 :
    nonnegative (changeVar (-49) (-46) 64 left) = true := by
  decide +kernel

theorem left_ok4 :
    nonnegative (changeVar (-23) (-20) 32 left) = true := by
  decide +kernel

theorem left_ok5 :
    nonnegative (changeVar (-20) (-17) 32 left) = true := by
  decide +kernel

theorem left_ok6 :
    nonnegative (changeVar (-68) (-65) 128 left) = true := by
  decide +kernel

theorem left_ok7 :
    nonnegative (changeVar (-130) (-127) 256 left) = true := by
  decide +kernel

theorem left_ok8 :
    nonnegative (changeVar (-127) (-124) 256 left) = true := by
  decide +kernel

theorem left_ok9 :
    nonnegative (changeVar (-31) (-28) 64 left) = true := by
  decide +kernel

theorem left_ok10 :
    nonnegative (changeVar (-14) (-11) 32 left) = true := by
  decide +kernel

theorem left_ok11 :
    nonnegative (changeVar (-11) (-8) 32 left) = true := by
  decide +kernel

theorem left_ok12 :
    nonnegative (changeVar (-4) (-1) 16 left) = true := by
  decide +kernel

theorem left_ok13 :
    nonnegative (changeVar (-4) (-1) 64 left) = true := by
  decide +kernel

theorem left_ok14 :
    nonnegative (changeVar (-2) (1) 128 left) = true := by
  decide +kernel

theorem left_ok15 :
    nonnegative (changeVar (1) (4) 128 left) = true := by
  decide +kernel

theorem left_ok16 :
    nonnegative (changeVar (1) (4) 32 left) = true := by
  decide +kernel

theorem left_ok17 :
    nonnegative (changeVar (2) (5) 16 left) = true := by
  decide +kernel

theorem left_ok18 :
    nonnegative (changeVar (40) (43) 128 left) = true := by
  decide +kernel

theorem left_ok19 :
    nonnegative (changeVar (43) (46) 128 left) = true := by
  decide +kernel

theorem left_ok20 :
    nonnegative (changeVar (23) (26) 64 left) = true := by
  decide +kernel

theorem left_ok21 :
    nonnegative (changeVar (13) (16) 32 left) = true := by
  decide +kernel

theorem left_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1/2) :
    0 ≤ evalP left x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [left, evalP]
  clear hi
  by_cases h0 : 32 * x < (-29:ℝ)
  · apply leaf left (-32) (-29) 32 left_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 32 * x < (-26:ℝ)
  · apply leaf left (-29) (-26) 32 left_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 64 * x < (-49:ℝ)
  · apply leaf left (-52) (-49) 64 left_ok2 <;> norm_num <;> linarith only [h1, h2]
  by_cases h3 : 64 * x < (-46:ℝ)
  · apply leaf left (-49) (-46) 64 left_ok3 <;> norm_num <;> linarith only [h2, h3]
  by_cases h4 : 32 * x < (-20:ℝ)
  · apply leaf left (-23) (-20) 32 left_ok4 <;> norm_num <;> linarith only [h3, h4]
  by_cases h5 : 32 * x < (-17:ℝ)
  · apply leaf left (-20) (-17) 32 left_ok5 <;> norm_num <;> linarith only [h4, h5]
  by_cases h6 : 128 * x < (-65:ℝ)
  · apply leaf left (-68) (-65) 128 left_ok6 <;> norm_num <;> linarith only [h5, h6]
  by_cases h7 : 256 * x < (-127:ℝ)
  · apply leaf left (-130) (-127) 256 left_ok7 <;> norm_num <;> linarith only [h6, h7]
  by_cases h8 : 256 * x < (-124:ℝ)
  · apply leaf left (-127) (-124) 256 left_ok8 <;> norm_num <;> linarith only [h7, h8]
  by_cases h9 : 64 * x < (-28:ℝ)
  · apply leaf left (-31) (-28) 64 left_ok9 <;> norm_num <;> linarith only [h8, h9]
  by_cases h10 : 32 * x < (-11:ℝ)
  · apply leaf left (-14) (-11) 32 left_ok10 <;> norm_num <;> linarith only [h9, h10]
  by_cases h11 : 32 * x < (-8:ℝ)
  · apply leaf left (-11) (-8) 32 left_ok11 <;> norm_num <;> linarith only [h10, h11]
  by_cases h12 : 16 * x < (-1:ℝ)
  · apply leaf left (-4) (-1) 16 left_ok12 <;> norm_num <;> linarith only [h11, h12]
  by_cases h13 : 64 * x < (-1:ℝ)
  · apply leaf left (-4) (-1) 64 left_ok13 <;> norm_num <;> linarith only [h12, h13]
  by_cases h14 : 128 * x < (1:ℝ)
  · apply leaf left (-2) (1) 128 left_ok14 <;> norm_num <;> linarith only [h13, h14]
  by_cases h15 : 128 * x < (4:ℝ)
  · apply leaf left (1) (4) 128 left_ok15 <;> norm_num <;> linarith only [h14, h15]
  by_cases h16 : 32 * x < (4:ℝ)
  · apply leaf left (1) (4) 32 left_ok16 <;> norm_num <;> linarith only [h15, h16]
  by_cases h17 : 16 * x < (5:ℝ)
  · apply leaf left (2) (5) 16 left_ok17 <;> norm_num <;> linarith only [h16, h17]
  by_cases h18 : 128 * x < (43:ℝ)
  · apply leaf left (40) (43) 128 left_ok18 <;> norm_num <;> linarith only [h17, h18]
  by_cases h19 : 128 * x < (46:ℝ)
  · apply leaf left (43) (46) 128 left_ok19 <;> norm_num <;> linarith only [h18, h19]
  by_cases h20 : 64 * x < (26:ℝ)
  · apply leaf left (23) (26) 64 left_ok20 <;> norm_num <;> linarith only [h19, h20]
  apply leaf left (13) (16) 32 left_ok21 <;> norm_num <;> linarith only [h20, h]

#print axioms left_sign

def right : List ℤ := [-49953825802250125081845579756414702487412479184409694936100063021553490318, 99907539341513676240462901155117760942184941715765973502725722265412800000, 21613534012227726218803187819490388416883197233341897130330082988800000, 1101894012051330113247729835152420697488563989234083231401493600270400000, 17952625248717375658324064896448148528652672571698421804826432077798400000, 86803473645389592124668969483646395635945164750798610194449914874614400000, -69561928326754213719755303514891570567133480476928000000000000000000000000, -1687648485363339961706428583426875313045658788352000000000000000000000000000, -3769514104690743787828920058057567732538172211200000000000000000000000000000, 4806179838649099494576488192282846893044531200000000000000000000000000000000, 31371222072340541278862909708751202654617600000000000000000000000000000000000, 37900028211030432739567867669916418048000000000000000000000000000000000000000, -29232753518205672509191323436974080000000000000000000000000000000000000000000, -125668380462411371622648123280588800000000000000000000000000000000000000000000, -140711074856288893208317290086400000000000000000000000000000000000000000000000, -72682614719846516840936243200000000000000000000000000000000000000000000000000, -14850822266153228618956800000000000000000000000000000000000000000000000000000]

theorem right_ok0 :
    nonnegative (changeVar (500) (503) 1000 right) = true := by
  decide +kernel

theorem right_sign {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 503/1000) :
    0 ≤ evalP right x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [right, evalP]
  clear hi
  apply leaf right (500) (503) 1000 right_ok0 <;> norm_num <;> linarith only [lo, h]

#print axioms right_sign

theorem identity (x : ℝ) : evalP left x = 49953826887105009883468503675211733090268107500800119789769869544652800000 * (price x - toll x) := by
  simp only [left,evalP,price,toll,Short.kernel, Angular.lower,unit,T_zero, T_one, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16]
  push_cast
  ring

theorem shift (x : ℝ) :
    evalP right x = 2*evalP left x + 99907653774210019766937007350423466180536215001600239579539739089305600000*(x-1/2) := by
  simp only [left,right,evalP]
  push_cast
  ring

theorem low {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1/2) : toll x ≤ price x := by
  linarith only [left_sign lo hi,identity x]

theorem high {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 0.503) :
    toll x ≤ price x + (x-1/2) := by
  have u := right_sign lo (show x ≤ 503/1000 by linarith only [hi])
  linarith only [u,identity x,shift x]

theorem pair {ι : Type*} [DecidableEq ι] {t : ι → ι → ℝ} {i j : ι}
    (ne : i ≠ j) (lo : -1 ≤ t i j) (hi : t i j ≤ 0.503) :
    toll (t i j) ≤ price (t i j) + excess t i j := by
  by_cases h : 1/2 < t i j
  · simpa only [excess,if_pos (And.intro ne h)] using high h.le hi
  · rw [excess,if_neg (show ¬(i ≠ j ∧ 1/2 < t i j) from fun k => h k.2),add_zero]
    exact low lo (le_of_not_gt h)

#print axioms identity
#print axioms shift
#print axioms low
#print axioms high
#print axioms pair
end EdgeU
end D4
