import PaymentLinear
import PaymentKMatch
import PaymentNorm
import PaymentCreditG1
import PaymentCreditG2
import PaymentCreditG3
import PaymentCreditG4
import PaymentCreditG5
import PaymentCreditG6
import PaymentCreditG7
import PaymentCreditG8
import PaymentCreditG9
import PaymentCreditG10
import PaymentCreditG11

namespace D4.Pin.Charge.Quartet.Settlement
open Seed Six Six.Frac Kernel.SpinLiteral
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
noncomputable section

def first : ℤ := widenWord% 256 448 5300541194335152988749892502228755547482451690626856874364818603877859328 16 Match.partner

theorem firstOK : Unsigned.widen 256 448 (3 * 2^240) 6 16 Match.partner = first := by
  decide +kernel

def ext9 : ℤ := extendWord% 448 1017703909312349373839979360427921065116630724600356519878045171944548990976 15 G9.paid

theorem ext9OK : Unsigned.up 448 1017703909312349373839979360427921065116630724600356519878045171944548990976 15 G9.paid = ext9 := by decide +kernel

def ext11 : ℤ := extendWord% 448 36637340735244577458239256975405158344198706085612834715609626190003763675136 15 G11.paid

theorem ext11OK : Unsigned.up 448 36637340735244577458239256975405158344198706085612834715609626190003763675136 15 G11.paid = ext11 := by decide +kernel

def remainder : ℤ := linearWord% "62914560000000000000000000000000000 27832826868480159705901477453877379200 27832826868480159705901477453877379200 13916413434240079852950738726938689600 6958206717120039926475369363469344800 3479103358560019963237684681734672400 1739551679280009981618842340867336200 869775839640004990809421170433668100 1739551679280009981618842340867336200 27832826868480159705901477453877379200 27832826868480159705901477453877379200 111331307473920638823605909815509516800" [first,G1.paid,G2.paid,G3.paid,G4.paid,G5.paid,G6.paid,G7.paid,G8.paid,ext9,G10.paid,ext11]

theorem wordOK :
    (62914560000000000000000000000000000:ℕ) * first +
      (27832826868480159705901477453877379200:ℕ) * G1.paid +
      (27832826868480159705901477453877379200:ℕ) * G2.paid +
      (13916413434240079852950738726938689600:ℕ) * G3.paid +
      (6958206717120039926475369363469344800:ℕ) * G4.paid +
      (3479103358560019963237684681734672400:ℕ) * G5.paid +
      (1739551679280009981618842340867336200:ℕ) * G6.paid +
      (869775839640004990809421170433668100:ℕ) * G7.paid +
      (1739551679280009981618842340867336200:ℕ) * G8.paid +
      (27832826868480159705901477453877379200:ℕ) * ext9 +
      (27832826868480159705901477453877379200:ℕ) * G10.paid +
      (111331307473920638823605909815509516800:ℕ) * ext11 = remainder := by decide +kernel

theorem small : clip 448 224 6 16 remainder = remainder := by decide +kernel

def amount (x y z u v t : ℝ) : ℝ :=
  atR x y z u v t (Formula.kfour Match.pair) + alpha * (
    atR x y z u v t (S4.part .one 20001 40000 G1.coeff) +
    atR x y z u v t (S4.part .det4 20001 40000 G2.coeff) +
    atR x y z u v t (S4.part (.es 1) 1 2 G3.coeff) +
    atR x y z u v t (S4.part (.es 2) 1 2 G4.coeff) +
    atR x y z u v t (S4.part (.es 3) 1 2 G5.coeff) +
    atR x y z u v t (S4.part (.es 4) 1 2 G6.coeff) +
    atR x y z u v t (S4.part (.es 5) 1 2 G7.coeff) +
    atR x y z u v t (S4.part (.es 6) 1 2 G8.coeff) +
    atR x y z u v t (S4.part (.em 1) 20001 40000 G9.coeff) +
    atR x y z u v t (S4.part (.em 2) 20001 40000 G10.coeff) +
    atR x y z u v t (S4.part (.em 3) 20001 40000 G11.coeff))

theorem represented (x y z u v t : ℝ) :
    Rep 448 [x,y,z,u,v,t] 16 5477458730022290092498335476673437759375915603664473229908267578055220953697992335420296595777937464061248457932800 remainder
      ((400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000:ℝ) * amount x y z u v t) := by
  have h₀ := Unsigned.widen_rep (Match.disjoint x y z u v t) (by decide) 448
  rw [show [x,y,z,u,v,t].length = 6 from rfl, firstOK] at h₀
  have t0 := h₀.pairPrice (C:=62914560000000000000000000000000000) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (by decide)
  have t1 := Rep.credit (w:=448) (d:=16) (b:=42404329554681223909999140017830044379859613525014854994918548831022874624) (a:=G1.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G1.coeff) (E:=1) (C:=27832826868480159705901477453877379200) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=.one) (c:=20001) (k:=40000)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G1.term x y z u v t)) (by decide)
  have t2 := Rep.credit (w:=448) (d:=16) (b:=1017703909312349373839979360427921065116630724600356519878045171944548990976) (a:=G2.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G2.coeff) (E:=1) (C:=27832826868480159705901477453877379200) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=.det4) (c:=20001) (k:=40000)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G2.term x y z u v t)) (by decide)
  have t3 := Rep.credit (w:=448) (d:=16) (b:=1017703909312349373839979360427921065116630724600356519878045171944548990976) (a:=G3.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G3.coeff) (E:=2) (C:=13916413434240079852950738726938689600) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.es 1)) (c:=1) (k:=2)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G3.term x y z u v t)) (by decide)
  have t4 := Rep.credit (w:=448) (d:=16) (b:=10177039093123493738399793604279210651166307246003565198780451719445489909760) (a:=G4.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G4.coeff) (E:=4) (C:=6958206717120039926475369363469344800) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.es 2)) (c:=1) (k:=2)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G4.term x y z u v t)) (by decide)
  have t5 := Rep.credit (w:=448) (d:=16) (b:=54277541829991966604798899222822456806220305312019014393495742503709279518720) (a:=G5.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G5.coeff) (E:=8) (C:=3479103358560019963237684681734672400) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.es 3)) (c:=1) (k:=2)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G5.term x y z u v t)) (by decide)
  have t6 := Rep.credit (w:=448) (d:=16) (b:=162832625489975899814396697668467370418660915936057043180487227511127838556160) (a:=G6.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G6.coeff) (E:=16) (C:=1739551679280009981618842340867336200) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.es 4)) (c:=1) (k:=2)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G6.term x y z u v t)) (by decide)
  have t7 := Rep.credit (w:=448) (d:=16) (b:=260532200783961439703034716269547792669857465497691269088779564017804541689856) (a:=G7.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G7.coeff) (E:=32) (C:=869775839640004990809421170433668100) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.es 5)) (c:=1) (k:=2)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G7.term x y z u v t)) (by decide)
  have t8 := Rep.credit (w:=448) (d:=16) (b:=173688133855974293135356477513031861779904976998460846059186376011869694459904) (a:=G8.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G8.coeff) (E:=64) (C:=1739551679280009981618842340867336200) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.es 6)) (c:=1) (k:=2)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G8.term x y z u v t)) (by decide)
  have t9 := Rep.credit (w:=448) (d:=16) (b:=1017703909312349373839979360427921065116630724600356519878045171944548990976) (a:=ext9) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G9.coeff) (E:=1) (C:=27832826868480159705901477453877379200) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.em 1)) (c:=20001) (k:=40000)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact ((G9.term x y z u v t).up (by decide) ext9OK)) (by decide)
  have t10 := Rep.credit (w:=448) (d:=16) (b:=9159335183811144364559814243851289586049676521403208678902406547500940918784) (a:=G10.paid) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G10.coeff) (E:=1) (C:=27832826868480159705901477453877379200) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.em 2)) (c:=20001) (k:=40000)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact (G10.term x y z u v t)) (by decide)
  have t11 := Rep.credit (w:=448) (d:=16) (b:=36637340735244577458239256975405158344198706085612834715609626190003763675136) (a:=ext11) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (t:=t) (p:=G11.coeff) (E:=1) (C:=111331307473920638823605909815509516800) (N:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (g:=(.em 3)) (c:=20001) (k:=40000)
    (by norm_num only [Nat.cast_ofNat, Nat.cast_one]; exact ((G11.term x y z u v t).up (by decide) ext11OK)) (by decide)
  have q := (((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).eq_word wordOK
  unfold amount
  simp only [mul_add,←mul_assoc,←add_assoc]
  norm_num only [Nat.cast_ofNat] at q
  exact q

theorem bound (x y z u v t : ℝ) (unit : ∀ X ∈ [x,y,z,u,v,t], |X| ≤ 1) :
    amount x y z u v t ≤ fee4 := by
  have h := Rep.fee_bound (k:=224) (D:=400657722501518603433213070041670406492399135784473175567206210529656832000000000000000000000000000000) (V:=amount x y z u v t) (a:=1000000000)
    (w:=448) (d:=16) (b:=5477458730022290092498335476673437759375915603664473229908267578055220953697992335420296595777937464061248457932800) (z:=remainder) (x:=x) (y:=y) (t:=z) (u:=u) (v:=v) (r:=t)
    (by norm_num only [Nat.cast_ofNat]; exact represented x y z u v t)
    (by decide) (by decide) (by decide) small (by decide) (by decide) (by decide +kernel) unit
  norm_num only [Nat.cast_ofNat] at h
  exact h

#print axioms wordOK
#print axioms small
#print axioms represented
#print axioms bound
end
end D4.Pin.Charge.Quartet.Settlement
