import CountFreeGrams
import CountSingleton
import Mathlib.Tactic.IntervalCases

/-! Physical free kernel of the exact-mass payload. Its degree-six
    Bernstein Gram uses inward fraction b, so h = 1-b in the checker. -/
noncomputable section
namespace D4.MassData
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def block (k : ℕ) := #[gram1, gram2, gram3, gram4, gram5, gram6, gram7, gram8, gram9, gram10, gram11, gram12, gram13, gram14, gram15, gram16][k]?.getD #[]
def den : ℝ := 6277101735386680763835789423207666416102355444464034512896
def bern (b : ℝ) (i : ℕ) := (Nat.choose 6 i:ℝ)*b^(6-i)*(1-b)^i

def poly (k : ℕ) (x y : ℝ) :=
  ∑ i ∈ range 7, ∑ j ∈ range 7, bern x i * bern y j * Table.value den (block k) i j

def free (t x y : ℝ) :=
  ∑ k ∈ range 16, Short.zonal (k+1) t * poly k x y

theorem blockPSD (k : ℕ) (h : k ∈ range 16) :
    Zonal.PSD (range 7) (Table.value den (block k)) := by
  rw [mem_range] at h
  interval_cases k
  · exact gram1_psd
  · exact gram2_psd
  · exact gram3_psd
  · exact gram4_psd
  · exact gram5_psd
  · exact gram6_psd
  · exact gram7_psd
  · exact gram8_psd
  · exact gram9_psd
  · exact gram10_psd
  · exact gram11_psd
  · exact gram12_psd
  · exact gram13_psd
  · exact gram14_psd
  · exact gram15_psd
  · exact gram16_psd

theorem positive {ι : Type*} {S : Finset ι} {t : ι → ι → ℝ}
    (phys : Physical.Realized S t) (b : ι → ℝ) :
    Zonal.PSD S (fun i j => free (t i j) (b i) (b j)) := by
  obtain ⟨u,h,rfl⟩ := phys
  refine Zonal.PSD.sum (f:=fun k i j => Short.zonal (k+1)
    (@inner ℝ _ _ (u i) (u j)) * poly k (b i) (b j)) ?_
  intro k hk
  exact Physical.free_product h ((blockPSD k hk).bilinear S (fun i => bern (b i))) (k+1)

def total (i j : ℕ) := Table.isum (fun k => Table.get (block k) i j) 16

lemma totalValue (i j : ℕ) :
    (∑ k ∈ range 16, Table.value den (block k) i j) = (total i j:ℝ) / den := by
  simp only [total,Table.isumReal,Table.value,div_eq_mul_inv,sum_mul]

lemma collect (b : ℝ) : free 1 b b =
    ∑ i ∈ range 7, ∑ j ∈ range 7, bern b i * bern b j * ((total i j:ℝ)/den) := by
  simp only [free,Short.zonal_diag,one_mul,poly]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum,totalValue]

theorem onDiag (b : ℝ) : free 1 b b = diagonal b := by
  have e00 : total 0 0 = 13343458027211222909848846276622366347779940675404964036608 := by decide +kernel
  have e01 : total 0 1 = 21482244094576081593497175795623305409930033504357246304256 := by decide +kernel
  have e02 : total 0 2 = 27652094486959636776307705779568222746294828692378606370816 := by decide +kernel
  have e03 : total 0 3 = 55259850680134543158210565356234364400334874404144474488832 := by decide +kernel
  have e04 : total 0 4 = 73532854212468783894878467781579217035444044825348758568960 := by decide +kernel
  have e05 : total 0 5 = -4965187102358365294570091146021620957405845871679105925120 := by decide +kernel
  have e06 : total 0 6 = 1167111572849435207901565339639807326307953346809666037874688 := by decide +kernel
  have e10 : total 1 0 = 21482244094576081593497175795623305409930033504357246304256 := by decide +kernel
  have e11 : total 1 1 = 104210023885290107930167665625834822898136600021882562936832 := by decide +kernel
  have e12 : total 1 2 = -223575159962620619490876371580138090692198667143901888905216 := by decide +kernel
  have e13 : total 1 3 = 774391324231886590768855771598222695550147817767312841244672 := by decide +kernel
  have e14 : total 1 4 = -1164172706080485805588650383182667780728743855989651713032192 := by decide +kernel
  have e15 : total 1 5 = 1831866657635465031077958632671061688812981217453436978593792 := by decide +kernel
  have e16 : total 1 6 = -3810060166324341017395964327054548004804539494181311086592 := by decide +kernel
  have e20 : total 2 0 = 27652094486959636776307705779568222746294828692378606370816 := by decide +kernel
  have e21 : total 2 1 = -223575159962620619490876371580138090692198667143901888905216 := by decide +kernel
  have e22 : total 2 2 = 1378664552008077765195930687792368291742287818998983855964160 := by decide +kernel
  have e23 : total 2 3 = -3627460210045718557810980961569746147545547098605854725767168 := by decide +kernel
  have e24 : total 2 4 = 7546765492317207174502224182549533066712604119547992743084032 := by decide +kernel
  have e25 : total 2 5 = -10682511328969943043983758512124581025801174884658261333639168 := by decide +kernel
  have e26 : total 2 6 = 14573109584831463027836099370369608670852792279393380413210624 := by decide +kernel
  have e30 : total 3 0 = 55259850680134543158210565356234364400334874404144474488832 := by decide +kernel
  have e31 : total 3 1 = 774391324231886590768855771598222695550147817767312841244672 := by decide +kernel
  have e32 : total 3 2 = -3627460210045718557810980961569746147545547098605854725767168 := by decide +kernel
  have e33 : total 3 3 = 11817399952133666721205883084381009778380920777410517984608256 := by decide +kernel
  have e34 : total 3 4 = -23908892894498790799523585279257957484838081634698985694298112 := by decide +kernel
  have e35 : total 3 5 = 36514757377280367134707103313240025782771183495836912123379712 := by decide +kernel
  have e36 : total 3 6 = -38097253250382571697959983500372564001027237771022452121403392 := by decide +kernel
  have e40 : total 4 0 = 73532854212468783894878467781579217035444044825348758568960 := by decide +kernel
  have e41 : total 4 1 = -1164172706080485805588650383182667780728743855989651713032192 := by decide +kernel
  have e42 : total 4 2 = 7546765492317207174502224182549533066712604119547992743084032 := by decide +kernel
  have e43 : total 4 3 = -23908892894498790799523585279257957484838081634698985694298112 := by decide +kernel
  have e44 : total 4 4 = 55464423161551113106187421248164888183209157633982337692729344 := by decide +kernel
  have e45 : total 4 5 = -88571398085772244096429574292388061783902017351057294183366656 := by decide +kernel
  have e46 : total 4 6 = 123055730055658302786050805891779303589133422979417799384891392 := by decide +kernel
  have e50 : total 5 0 = -4965187102358365294570091146021620957405845871679105925120 := by decide +kernel
  have e51 : total 5 1 = 1831866657635465031077958632671061688812981217453436978593792 := by decide +kernel
  have e52 : total 5 2 = -10682511328969943043983758512124581025801174884658261333639168 := by decide +kernel
  have e53 : total 5 3 = 36514757377280367134707103313240025782771183495836912123379712 := by decide +kernel
  have e54 : total 5 4 = -88571398085772244096429574292388061783902017351057294183366656 := by decide +kernel
  have e55 : total 5 5 = 154519884240004344678770748795416007750310209678472800030949376 := by decide +kernel
  have e56 : total 5 6 = -214641511440044292880494171580784764395615399686962205580853248 := by decide +kernel
  have e60 : total 6 0 = 1167111572849435207901565339639807326307953346809666037874688 := by decide +kernel
  have e61 : total 6 1 = -3810060166324341017395964327054548004804539494181311086592 := by decide +kernel
  have e62 : total 6 2 = 14573109584831463027836099370369608670852792279393380413210624 := by decide +kernel
  have e63 : total 6 3 = -38097253250382571697959983500372564001027237771022452121403392 := by decide +kernel
  have e64 : total 6 4 = 123055730055658302786050805891779303589133422979417799384891392 := by decide +kernel
  have e65 : total 6 5 = -214641511440044292880494171580784764395615399686962205580853248 := by decide +kernel
  have e66 : total 6 6 = 484323028068932138030045108220728156221279950422065593651822592 := by decide +kernel
  rw [collect]
  simp only [sum_range_succ,sum_range_zero,e00, e01, e02, e03, e04, e05, e06, e10, e11, e12, e13, e14, e15, e16, e20, e21, e22, e23, e24, e25, e26, e30, e31, e32, e33, e34, e35, e36, e40, e41, e42, e43, e44, e45, e46, e50, e51, e52, e53, e54, e55, e56, e60, e61, e62, e63, e64, e65, e66]
  norm_num [bern,den,diagonal,Nat.choose]
  ring

theorem exactSingleton {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1) :
    (b^3)^2*free 1 b b/2 + b^3*(1-b^3) + γ*(78*b^3/24 - 1) ≤
      b^3*((24-b^3)*allowance b) + b^3*(Costs.m0/24) + Costs.m1 := by
  rw [onDiag]
  exact singleton lo hi

#print axioms blockPSD
#print axioms positive
#print axioms totalValue
#print axioms collect
#print axioms onDiag
#print axioms exactSingleton
end D4.MassData
