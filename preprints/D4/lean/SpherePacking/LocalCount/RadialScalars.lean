import RadialQSound

namespace D4.Radial.Cube
open Credit.Triple
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

variable {x y z t : ℝ} {w : ℕ} {p : Q}

def bid0 (p : Q) :=
  Q.const (324773969851303) 281474976710656 * Q.cheb (Q.unit 3 4 p) 0 +
  Q.const (-4520171237242207) 2251799813685248 * Q.cheb (Q.unit 3 4 p) 1 +
  Q.const (-3130732507731375) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 2 +
  Q.const (-3615474466279563) 2251799813685248 * Q.cheb (Q.unit 3 4 p) 3 +
  Q.const (-5004135312467355) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 4 +
  Q.const (-1218419482795899) 2251799813685248 * Q.cheb (Q.unit 3 4 p) 5 +
  Q.const (-903579688411547) 576460752303423488 * Q.cheb (Q.unit 3 4 p) 6 +
  Q.const (4423425691921627) 36028797018963968 * Q.cheb (Q.unit 3 4 p) 7 +
  Q.const (3105669496815891) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 8 +
  Q.const (3536867083862983) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 9 +
  Q.const (2526461645827593) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 10 +
  Q.const (8084380994222233) 72057594037927936 * Q.cheb (Q.unit 3 4 p) 11 +
  Q.const (9003233302689387) 144115188075855872 * Q.cheb (Q.unit 3 4 p) 12 +
  Q.const (4389917549003593) 144115188075855872 * Q.cheb (Q.unit 3 4 p) 13 +
  Q.const (6071495591175653) 576460752303423488 * Q.cheb (Q.unit 3 4 p) 14 +
  Q.const (3162729855447985) 1152921504606846976 * Q.cheb (Q.unit 3 4 p) 15 +
  Q.const (5823251962090699) 18446744073709551616 * Q.cheb (Q.unit 3 4 p) 16

theorem bid0_valid (h : p.Valid w x y z t) :
    (bid0 p).Valid w x y z (Radial.price0 t) := by
  have u := h.unit 3 (by decide : 0 < 4)
  have t0 := (Q.const_valid (324773969851303:ℤ) (by decide : 0 < 281474976710656)).mul (u.cheb 0)
  have t1 := (Q.const_valid (-4520171237242207:ℤ) (by decide : 0 < 2251799813685248)).mul (u.cheb 1)
  have t2 := (Q.const_valid (-3130732507731375:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 2)
  have t3 := (Q.const_valid (-3615474466279563:ℤ) (by decide : 0 < 2251799813685248)).mul (u.cheb 3)
  have t4 := (Q.const_valid (-5004135312467355:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 4)
  have t5 := (Q.const_valid (-1218419482795899:ℤ) (by decide : 0 < 2251799813685248)).mul (u.cheb 5)
  have t6 := (Q.const_valid (-903579688411547:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 6)
  have t7 := (Q.const_valid (4423425691921627:ℤ) (by decide : 0 < 36028797018963968)).mul (u.cheb 7)
  have t8 := (Q.const_valid (3105669496815891:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 8)
  have t9 := (Q.const_valid (3536867083862983:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 9)
  have t10 := (Q.const_valid (2526461645827593:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 10)
  have t11 := (Q.const_valid (8084380994222233:ℤ) (by decide : 0 < 72057594037927936)).mul (u.cheb 11)
  have t12 := (Q.const_valid (9003233302689387:ℤ) (by decide : 0 < 144115188075855872)).mul (u.cheb 12)
  have t13 := (Q.const_valid (4389917549003593:ℤ) (by decide : 0 < 144115188075855872)).mul (u.cheb 13)
  have t14 := (Q.const_valid (6071495591175653:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 14)
  have t15 := (Q.const_valid (3162729855447985:ℤ) (by decide : 0 < 1152921504606846976)).mul (u.cheb 15)
  have t16 := (Q.const_valid (5823251962090699:ℤ) (by decide : 0 < 18446744073709551616)).mul (u.cheb 16)
  convert ((((((((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).add t12).add t13).add t14).add t15).add t16) using 1
  · rfl
  · norm_num [Radial.price0]

#print axioms bid0_valid

def bid1 (p : Q) :=
  Q.const (1501128772787567) 1125899906842624 * Q.cheb (Q.unit 3 4 p) 0 +
  Q.const (-2270748837367871) 2251799813685248 * Q.cheb (Q.unit 3 4 p) 1 +
  Q.const (1226146236917855) 2251799813685248 * Q.cheb (Q.unit 3 4 p) 2 +
  Q.const (-4905477540596205) 4503599627370496 * Q.cheb (Q.unit 3 4 p) 3 +
  Q.const (-3514662297185449) 4503599627370496 * Q.cheb (Q.unit 3 4 p) 4 +
  Q.const (-8215270586203087) 9007199254740992 * Q.cheb (Q.unit 3 4 p) 5 +
  Q.const (-832601705990071) 1125899906842624 * Q.cheb (Q.unit 3 4 p) 6 +
  Q.const (-126030878366665) 281474976710656 * Q.cheb (Q.unit 3 4 p) 7 +
  Q.const (-3331870947885885) 9007199254740992 * Q.cheb (Q.unit 3 4 p) 8 +
  Q.const (-1322594882066799) 9007199254740992 * Q.cheb (Q.unit 3 4 p) 9 +
  Q.const (-5693504352564339) 36028797018963968 * Q.cheb (Q.unit 3 4 p) 10 +
  Q.const (-1211217438493947) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 11 +
  Q.const (-6603530374711145) 72057594037927936 * Q.cheb (Q.unit 3 4 p) 12 +
  Q.const (-538833540284207) 9007199254740992 * Q.cheb (Q.unit 3 4 p) 13 +
  Q.const (-7156988179695777) 144115188075855872 * Q.cheb (Q.unit 3 4 p) 14 +
  Q.const (-7485588676090577) 288230376151711744 * Q.cheb (Q.unit 3 4 p) 15 +
  Q.const (-235035272793073) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 16

theorem bid1_valid (h : p.Valid w x y z t) :
    (bid1 p).Valid w x y z (Radial.price1 t) := by
  have u := h.unit 3 (by decide : 0 < 4)
  have t0 := (Q.const_valid (1501128772787567:ℤ) (by decide : 0 < 1125899906842624)).mul (u.cheb 0)
  have t1 := (Q.const_valid (-2270748837367871:ℤ) (by decide : 0 < 2251799813685248)).mul (u.cheb 1)
  have t2 := (Q.const_valid (1226146236917855:ℤ) (by decide : 0 < 2251799813685248)).mul (u.cheb 2)
  have t3 := (Q.const_valid (-4905477540596205:ℤ) (by decide : 0 < 4503599627370496)).mul (u.cheb 3)
  have t4 := (Q.const_valid (-3514662297185449:ℤ) (by decide : 0 < 4503599627370496)).mul (u.cheb 4)
  have t5 := (Q.const_valid (-8215270586203087:ℤ) (by decide : 0 < 9007199254740992)).mul (u.cheb 5)
  have t6 := (Q.const_valid (-832601705990071:ℤ) (by decide : 0 < 1125899906842624)).mul (u.cheb 6)
  have t7 := (Q.const_valid (-126030878366665:ℤ) (by decide : 0 < 281474976710656)).mul (u.cheb 7)
  have t8 := (Q.const_valid (-3331870947885885:ℤ) (by decide : 0 < 9007199254740992)).mul (u.cheb 8)
  have t9 := (Q.const_valid (-1322594882066799:ℤ) (by decide : 0 < 9007199254740992)).mul (u.cheb 9)
  have t10 := (Q.const_valid (-5693504352564339:ℤ) (by decide : 0 < 36028797018963968)).mul (u.cheb 10)
  have t11 := (Q.const_valid (-1211217438493947:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 11)
  have t12 := (Q.const_valid (-6603530374711145:ℤ) (by decide : 0 < 72057594037927936)).mul (u.cheb 12)
  have t13 := (Q.const_valid (-538833540284207:ℤ) (by decide : 0 < 9007199254740992)).mul (u.cheb 13)
  have t14 := (Q.const_valid (-7156988179695777:ℤ) (by decide : 0 < 144115188075855872)).mul (u.cheb 14)
  have t15 := (Q.const_valid (-7485588676090577:ℤ) (by decide : 0 < 288230376151711744)).mul (u.cheb 15)
  have t16 := (Q.const_valid (-235035272793073:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 16)
  convert ((((((((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).add t12).add t13).add t14).add t15).add t16) using 1
  · rfl
  · norm_num [Radial.price1]

#print axioms bid1_valid

def bid2 (p : Q) :=
  Q.const (-2812544974491747) 562949953421312 * Q.cheb (Q.unit 3 4 p) 0 +
  Q.const (-301394200755815) 17592186044416 * Q.cheb (Q.unit 3 4 p) 1 +
  Q.const (-7772649822117831) 562949953421312 * Q.cheb (Q.unit 3 4 p) 2 +
  Q.const (-16388556661231) 1099511627776 * Q.cheb (Q.unit 3 4 p) 3 +
  Q.const (-3863979954324513) 281474976710656 * Q.cheb (Q.unit 3 4 p) 4 +
  Q.const (-6385838142201595) 562949953421312 * Q.cheb (Q.unit 3 4 p) 5 +
  Q.const (-2516176610329565) 281474976710656 * Q.cheb (Q.unit 3 4 p) 6 +
  Q.const (-1975352228952683) 281474976710656 * Q.cheb (Q.unit 3 4 p) 7 +
  Q.const (-5308500965978747) 1125899906842624 * Q.cheb (Q.unit 3 4 p) 8 +
  Q.const (-8375890553667351) 2251799813685248 * Q.cheb (Q.unit 3 4 p) 9 +
  Q.const (-775154146781047) 281474976710656 * Q.cheb (Q.unit 3 4 p) 10 +
  Q.const (-2364907318925551) 1125899906842624 * Q.cheb (Q.unit 3 4 p) 11 +
  Q.const (-7650961546612917) 4503599627370496 * Q.cheb (Q.unit 3 4 p) 12 +
  Q.const (-315526442017543) 281474976710656 * Q.cheb (Q.unit 3 4 p) 13 +
  Q.const (-1746755711655731) 2251799813685248 * Q.cheb (Q.unit 3 4 p) 14 +
  Q.const (-5632298421964339) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 15 +
  Q.const (-2769045661882165) 18014398509481984 * Q.cheb (Q.unit 3 4 p) 16

theorem bid2_valid (h : p.Valid w x y z t) :
    (bid2 p).Valid w x y z (Radial.price2 t) := by
  have u := h.unit 3 (by decide : 0 < 4)
  have t0 := (Q.const_valid (-2812544974491747:ℤ) (by decide : 0 < 562949953421312)).mul (u.cheb 0)
  have t1 := (Q.const_valid (-301394200755815:ℤ) (by decide : 0 < 17592186044416)).mul (u.cheb 1)
  have t2 := (Q.const_valid (-7772649822117831:ℤ) (by decide : 0 < 562949953421312)).mul (u.cheb 2)
  have t3 := (Q.const_valid (-16388556661231:ℤ) (by decide : 0 < 1099511627776)).mul (u.cheb 3)
  have t4 := (Q.const_valid (-3863979954324513:ℤ) (by decide : 0 < 281474976710656)).mul (u.cheb 4)
  have t5 := (Q.const_valid (-6385838142201595:ℤ) (by decide : 0 < 562949953421312)).mul (u.cheb 5)
  have t6 := (Q.const_valid (-2516176610329565:ℤ) (by decide : 0 < 281474976710656)).mul (u.cheb 6)
  have t7 := (Q.const_valid (-1975352228952683:ℤ) (by decide : 0 < 281474976710656)).mul (u.cheb 7)
  have t8 := (Q.const_valid (-5308500965978747:ℤ) (by decide : 0 < 1125899906842624)).mul (u.cheb 8)
  have t9 := (Q.const_valid (-8375890553667351:ℤ) (by decide : 0 < 2251799813685248)).mul (u.cheb 9)
  have t10 := (Q.const_valid (-775154146781047:ℤ) (by decide : 0 < 281474976710656)).mul (u.cheb 10)
  have t11 := (Q.const_valid (-2364907318925551:ℤ) (by decide : 0 < 1125899906842624)).mul (u.cheb 11)
  have t12 := (Q.const_valid (-7650961546612917:ℤ) (by decide : 0 < 4503599627370496)).mul (u.cheb 12)
  have t13 := (Q.const_valid (-315526442017543:ℤ) (by decide : 0 < 281474976710656)).mul (u.cheb 13)
  have t14 := (Q.const_valid (-1746755711655731:ℤ) (by decide : 0 < 2251799813685248)).mul (u.cheb 14)
  have t15 := (Q.const_valid (-5632298421964339:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 15)
  have t16 := (Q.const_valid (-2769045661882165:ℤ) (by decide : 0 < 18014398509481984)).mul (u.cheb 16)
  convert ((((((((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).add t12).add t13).add t14).add t15).add t16) using 1
  · rfl
  · norm_num [Radial.price2]

#print axioms bid2_valid

def allow (p : Q) :=
  Q.const (824269461337541) 18014398509481984 * p^9 * (1-p)^0 +
  Q.const (16339929343504911) 18014398509481984 * p^8 * (1-p)^1 +
  Q.const (23799654673541505) 9007199254740992 * p^7 * (1-p)^2 +
  Q.const (61523860192119507) 4503599627370496 * p^6 * (1-p)^3 +
  Q.const (404571929518052289) 18014398509481984 * p^5 * (1-p)^4 +
  Q.const (520151793332801175) 36028797018963968 * p^4 * (1-p)^5 +
  Q.const (60987677171407077) 4503599627370496 * p^3 * (1-p)^6 +
  Q.const (10377608279482899) 562949953421312 * p^2 * (1-p)^7 +
  Q.const (4494748994258031) 562949953421312 * p^1 * (1-p)^8 +
  Q.const (-3347568392246135) 18014398509481984 * p^0 * (1-p)^9

theorem allow_valid (h : p.Valid w x y z t) :
    (allow p).Valid w x y z (MassData.allowance t) := by
  have t0 := ((Q.const_valid (824269461337541:ℤ) (by decide : 0 < 18014398509481984)).mul (h.pow 9)).mul ((Q.one_valid.sub h).pow 0)
  have t1 := ((Q.const_valid (16339929343504911:ℤ) (by decide : 0 < 18014398509481984)).mul (h.pow 8)).mul ((Q.one_valid.sub h).pow 1)
  have t2 := ((Q.const_valid (23799654673541505:ℤ) (by decide : 0 < 9007199254740992)).mul (h.pow 7)).mul ((Q.one_valid.sub h).pow 2)
  have t3 := ((Q.const_valid (61523860192119507:ℤ) (by decide : 0 < 4503599627370496)).mul (h.pow 6)).mul ((Q.one_valid.sub h).pow 3)
  have t4 := ((Q.const_valid (404571929518052289:ℤ) (by decide : 0 < 18014398509481984)).mul (h.pow 5)).mul ((Q.one_valid.sub h).pow 4)
  have t5 := ((Q.const_valid (520151793332801175:ℤ) (by decide : 0 < 36028797018963968)).mul (h.pow 4)).mul ((Q.one_valid.sub h).pow 5)
  have t6 := ((Q.const_valid (60987677171407077:ℤ) (by decide : 0 < 4503599627370496)).mul (h.pow 3)).mul ((Q.one_valid.sub h).pow 6)
  have t7 := ((Q.const_valid (10377608279482899:ℤ) (by decide : 0 < 562949953421312)).mul (h.pow 2)).mul ((Q.one_valid.sub h).pow 7)
  have t8 := ((Q.const_valid (4494748994258031:ℤ) (by decide : 0 < 562949953421312)).mul (h.pow 1)).mul ((Q.one_valid.sub h).pow 8)
  have t9 := ((Q.const_valid (-3347568392246135:ℤ) (by decide : 0 < 18014398509481984)).mul (h.pow 0)).mul ((Q.one_valid.sub h).pow 9)
  convert (((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9) using 1
  · rfl
  · norm_num [MassData.allowance]

#print axioms allow_valid

def cap := Q.const 335810044166032083634088881503469141055121605239395704050798999755433 1269252593256149975911555050722497441454851488803821977600000000000000000000000

theorem cap_valid : cap.Valid w x y z Costs.m2 := by
  have h := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z)
    335810044166032083634088881503469141055121605239395704050798999755433 (by decide : 0 < 1269252593256149975911555050722497441454851488803821977600000000000000000000000)
  push_cast at h
  exact h

#print axioms cap_valid
end D4.Radial.Cube
