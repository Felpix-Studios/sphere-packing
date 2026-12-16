import CountInterval
import CountJoint

/-! Six angular signs for the exterior certificate. Corner k bounds
    B.link t x y by 1/100000 for t in [-1, end]:
    0: (x, y) = (0, 0), end 3/4
    1: (x, y) = (0, 1/2), end 3/4
    2: (x, y) = (0, 1), end 3/4
    3: (x, y) = (1/2, 1), end 3/4
    4: (x, y) = (1/2, 1/2), end 73/100
    5: (x, y) = (1, 1), end 73/100 -/
noncomputable section
namespace D4
namespace Short
namespace Joint
open SignCheck

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def deepInt0 : List ℤ := [902049166748228, 3035430018403125, -27812369464685000, -73280102348818750, 246829518807180000, 433128489969700000, -317464641241200000, -533723709945300000]

theorem deepInt0_ok0 :
    nonnegative (changeVar (-1000) (-403) 1000 deepInt0) = true := by
  decide +kernel

theorem deepInt0_ok1 :
    nonnegative (changeVar (-403) (-217) 1000 deepInt0) = true := by
  decide +kernel

theorem deepInt0_ok2 :
    nonnegative (changeVar (-217) (230) 1000 deepInt0) = true := by
  decide +kernel

theorem deepInt0_ok3 :
    nonnegative (changeVar (230) (279) 1000 deepInt0) = true := by
  decide +kernel

theorem deepInt0_ok4 :
    nonnegative (changeVar (279) (480) 1000 deepInt0) = true := by
  decide +kernel

theorem deepInt0_ok5 :
    nonnegative (changeVar (480) (750) 1000 deepInt0) = true := by
  decide +kernel

theorem deepInt0_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    0 ≤ evalP deepInt0 x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [deepInt0, evalP]
  clear hi
  by_cases h0 : 1000 * x < (-403:ℝ)
  · apply leaf deepInt0 (-1000) (-403) 1000 deepInt0_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 1000 * x < (-217:ℝ)
  · apply leaf deepInt0 (-403) (-217) 1000 deepInt0_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 1000 * x < (230:ℝ)
  · apply leaf deepInt0 (-217) (230) 1000 deepInt0_ok2 <;> norm_num <;> linarith only [h1, h2]
  by_cases h3 : 1000 * x < (279:ℝ)
  · apply leaf deepInt0 (230) (279) 1000 deepInt0_ok3 <;> norm_num <;> linarith only [h2, h3]
  by_cases h4 : 1000 * x < (480:ℝ)
  · apply leaf deepInt0 (279) (480) 1000 deepInt0_ok4 <;> norm_num <;> linarith only [h3, h4]
  apply leaf deepInt0 (480) (750) 1000 deepInt0_ok5 <;> norm_num <;> linarith only [h4, h]

theorem cornerId0 (x : ℝ) :
    evalP deepInt0 x = 72155450572800000 * (1/100000-B.link x (0) (0)) := by
  simp only [deepInt0, evalP, Bundle.link, B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7]
  simp only [zonal, U_one, U2, U3, U4, U5, U6, U7]
  push_cast
  ring

theorem corner0 {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    B.link x (0) (0) ≤ 1/100000 := by
  linarith only [deepInt0_sign lo hi,cornerId0 x]

def deepInt1 : List ℤ := [470225115183853, 984901471903125, -11799909157862500, -16075585273825000, 191556164319300000, 275828215359025000, -274739799182400000, -428854365070950000]

theorem deepInt1_ok0 :
    nonnegative (changeVar (-1000) (-366) 1000 deepInt1) = true := by
  decide +kernel

theorem deepInt1_ok1 :
    nonnegative (changeVar (-366) (39) 1000 deepInt1) = true := by
  decide +kernel

theorem deepInt1_ok2 :
    nonnegative (changeVar (39) (731) 1000 deepInt1) = true := by
  decide +kernel

theorem deepInt1_ok3 :
    nonnegative (changeVar (731) (750) 1000 deepInt1) = true := by
  decide +kernel

theorem deepInt1_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    0 ≤ evalP deepInt1 x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [deepInt1, evalP]
  clear hi
  by_cases h0 : 1000 * x < (-366:ℝ)
  · apply leaf deepInt1 (-1000) (-366) 1000 deepInt1_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 1000 * x < (39:ℝ)
  · apply leaf deepInt1 (-366) (39) 1000 deepInt1_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 1000 * x < (731:ℝ)
  · apply leaf deepInt1 (39) (731) 1000 deepInt1_ok2 <;> norm_num <;> linarith only [h1, h2]
  apply leaf deepInt1 (731) (750) 1000 deepInt1_ok3 <;> norm_num <;> linarith only [h2, h]

theorem cornerId1 (x : ℝ) :
    evalP deepInt1 x = 72155450572800000 * (1/100000-B.link x (0) (1/2)) := by
  simp only [deepInt1, evalP, Bundle.link, B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7]
  simp only [zonal, U_one, U2, U3, U4, U5, U6, U7]
  push_cast
  ring

theorem corner1 {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    B.link x (0) (1/2) ≤ 1/100000 := by
  linarith only [deepInt1_sign lo hi,cornerId1 x]

def deepInt2 : List ℤ := [5485866231354, -152232439228125, 601793021280000, 5875561685881250, 19468972833060000, 16932562964050000, -33144993874800000, -46283574313800000]

theorem deepInt2_ok0 :
    nonnegative (changeVar (-1000) (-598) 1000 deepInt2) = true := by
  decide +kernel

theorem deepInt2_ok1 :
    nonnegative (changeVar (-598) (-477) 1000 deepInt2) = true := by
  decide +kernel

theorem deepInt2_ok2 :
    nonnegative (changeVar (-477) (59) 1000 deepInt2) = true := by
  decide +kernel

theorem deepInt2_ok3 :
    nonnegative (changeVar (59) (198) 1000 deepInt2) = true := by
  decide +kernel

theorem deepInt2_ok4 :
    nonnegative (changeVar (198) (750) 1000 deepInt2) = true := by
  decide +kernel

theorem deepInt2_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    0 ≤ evalP deepInt2 x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [deepInt2, evalP]
  clear hi
  by_cases h0 : 1000 * x < (-598:ℝ)
  · apply leaf deepInt2 (-1000) (-598) 1000 deepInt2_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 1000 * x < (-477:ℝ)
  · apply leaf deepInt2 (-598) (-477) 1000 deepInt2_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 1000 * x < (59:ℝ)
  · apply leaf deepInt2 (-477) (59) 1000 deepInt2_ok2 <;> norm_num <;> linarith only [h1, h2]
  by_cases h3 : 1000 * x < (198:ℝ)
  · apply leaf deepInt2 (59) (198) 1000 deepInt2_ok3 <;> norm_num <;> linarith only [h2, h3]
  apply leaf deepInt2 (198) (750) 1000 deepInt2_ok4 <;> norm_num <;> linarith only [h3, h]

theorem cornerId2 (x : ℝ) :
    evalP deepInt2 x = 10307921510400000 * (1/100000-B.link x (0) (1)) := by
  simp only [deepInt2, evalP, Bundle.link, B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7]
  simp only [zonal, U_one, U2, U3, U4, U5, U6, U7]
  push_cast
  ring

theorem corner2 {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    B.link x (0) (1) ≤ 1/100000 := by
  linarith only [deepInt2_sign lo hi,cornerId2 x]

def deepInt3 : List ℤ := [293010709957239, -1952697369525000, 6664783653772500, 35643166173540625, 47076126479820000, 11518783648925000, -100395029198400000, -130163220308625000]

theorem deepInt3_ok0 :
    nonnegative (changeVar (-1000) (-436) 1000 deepInt3) = true := by
  decide +kernel

theorem deepInt3_ok1 :
    nonnegative (changeVar (-436) (217) 1000 deepInt3) = true := by
  decide +kernel

theorem deepInt3_ok2 :
    nonnegative (changeVar (217) (750) 1000 deepInt3) = true := by
  decide +kernel

theorem deepInt3_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    0 ≤ evalP deepInt3 x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [deepInt3, evalP]
  clear hi
  by_cases h0 : 1000 * x < (-436:ℝ)
  · apply leaf deepInt3 (-1000) (-436) 1000 deepInt3_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 1000 * x < (217:ℝ)
  · apply leaf deepInt3 (-436) (217) 1000 deepInt3_ok1 <;> norm_num <;> linarith only [h0, h1]
  apply leaf deepInt3 (217) (750) 1000 deepInt3_ok2 <;> norm_num <;> linarith only [h1, h]

theorem cornerId3 (x : ℝ) :
    evalP deepInt3 x = 36077725286400000 * (1/100000-B.link x (1/2) (1)) := by
  simp only [deepInt3, evalP, Bundle.link, B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7]
  simp only [zonal, U_one, U2, U3, U4, U5, U6, U7]
  push_cast
  ring

theorem corner3 {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (3/4)) :
    B.link x (1/2) (1) ≤ 1/100000 := by
  linarith only [deepInt3_sign lo hi,cornerId3 x]

def deepInt4 : List ℤ := [1056246535098331, -2920493267146875, 1529658149682500, 55210747073256250, 285708417278940000, 298865782656875000, -475529857579200000, -689180805688200000]

theorem deepInt4_ok0 :
    nonnegative (changeVar (-1000) (-366) 1000 deepInt4) = true := by
  decide +kernel

theorem deepInt4_ok1 :
    nonnegative (changeVar (-366) (285) 1000 deepInt4) = true := by
  decide +kernel

theorem deepInt4_ok2 :
    nonnegative (changeVar (285) (730) 1000 deepInt4) = true := by
  decide +kernel

theorem deepInt4_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (73/100)) :
    0 ≤ evalP deepInt4 x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [deepInt4, evalP]
  clear hi
  by_cases h0 : 1000 * x < (-366:ℝ)
  · apply leaf deepInt4 (-1000) (-366) 1000 deepInt4_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 1000 * x < (285:ℝ)
  · apply leaf deepInt4 (-366) (285) 1000 deepInt4_ok1 <;> norm_num <;> linarith only [h0, h1]
  apply leaf deepInt4 (285) (730) 1000 deepInt4_ok2 <;> norm_num <;> linarith only [h1, h]

theorem cornerId4 (x : ℝ) :
    evalP deepInt4 x = 144310901145600000 * (1/100000-B.link x (1/2) (1/2)) := by
  simp only [deepInt4, evalP, Bundle.link, B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7]
  simp only [zonal, U_one, U2, U3, U4, U5, U6, U7]
  push_cast
  ring

theorem corner4 {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (73/100)) :
    B.link x (1/2) (1/2) ≤ 1/100000 := by
  linarith only [deepInt4_sign lo hi,cornerId4 x]

def deepInt5 : List ℤ := [1133641776209478, -6745162403503125, 22446583466130000, 101443732892993750, 52021696087860000, -72452806152650000, -169565159670000000, -196667861037900000]

theorem deepInt5_ok0 :
    nonnegative (changeVar (-1000) (-392) 1000 deepInt5) = true := by
  decide +kernel

theorem deepInt5_ok1 :
    nonnegative (changeVar (-392) (254) 1000 deepInt5) = true := by
  decide +kernel

theorem deepInt5_ok2 :
    nonnegative (changeVar (254) (730) 1000 deepInt5) = true := by
  decide +kernel

theorem deepInt5_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (73/100)) :
    0 ≤ evalP deepInt5 x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [deepInt5, evalP]
  clear hi
  by_cases h0 : 1000 * x < (-392:ℝ)
  · apply leaf deepInt5 (-1000) (-392) 1000 deepInt5_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 1000 * x < (254:ℝ)
  · apply leaf deepInt5 (-392) (254) 1000 deepInt5_ok1 <;> norm_num <;> linarith only [h0, h1]
  apply leaf deepInt5 (254) (730) 1000 deepInt5_ok2 <;> norm_num <;> linarith only [h1, h]

theorem cornerId5 (x : ℝ) :
    evalP deepInt5 x = 72155450572800000 * (1/100000-B.link x (1) (1)) := by
  simp only [deepInt5, evalP, Bundle.link, B, Bundle.plus, Bundle.term, Pi.add_apply, block1, block2, block3, block4, block5, block6, block7]
  simp only [zonal, U_one, U2, U3, U4, U5, U6, U7]
  push_cast
  ring

theorem corner5 {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (73/100)) :
    B.link x (1) (1) ≤ 1/100000 := by
  linarith only [deepInt5_sign lo hi,cornerId5 x]

#print axioms corner0
end Joint
end Short
end D4
