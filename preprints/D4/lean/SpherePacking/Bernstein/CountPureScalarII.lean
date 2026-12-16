import CountQBasisSound
import CountBanks
import CountEdgeII

namespace D4.Credit.Triple.PureII
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

noncomputable section

def price (p : Q) : Q :=
  Q.const (-4752155175000705) 576460752303423488 * Q.cheb (Q.unit 257423 500000 p) 0 +
  Q.const (2514612490228177) 72057594037927936 * Q.cheb (Q.unit 257423 500000 p) 1 +
  Q.const (6016169228227717) 2305843009213693952 * Q.cheb (Q.unit 257423 500000 p) 2 +
  Q.const (-5429694924425269) 9223372036854775808 * Q.cheb (Q.unit 257423 500000 p) 3 +
  Q.const (-678892697106925) 576460752303423488 * Q.cheb (Q.unit 257423 500000 p) 4 +
  Q.const (-8905488013590537) 4611686018427387904 * Q.cheb (Q.unit 257423 500000 p) 5 +
  Q.const (-1460886087707607) 576460752303423488 * Q.cheb (Q.unit 257423 500000 p) 6 +
  Q.const (-5823731518742267) 2305843009213693952 * Q.cheb (Q.unit 257423 500000 p) 7 +
  Q.const (-2773517240330987) 1152921504606846976 * Q.cheb (Q.unit 257423 500000 p) 8 +
  Q.const (-1134453146122641) 576460752303423488 * Q.cheb (Q.unit 257423 500000 p) 9 +
  Q.const (-6804356682315791) 4611686018427387904 * Q.cheb (Q.unit 257423 500000 p) 10 +
  Q.const (-8655218660052845) 9223372036854775808 * Q.cheb (Q.unit 257423 500000 p) 11 +
  Q.const (-4825804496892081) 9223372036854775808 * Q.cheb (Q.unit 257423 500000 p) 12 +
  Q.const (-8039644013373293) 36893488147419103232 * Q.cheb (Q.unit 257423 500000 p) 13 +
  Q.const (-5347884887824391) 73786976294838206464 * Q.cheb (Q.unit 257423 500000 p) 14 +
  Q.const (-2852502176417057) 590295810358705651712 * Q.cheb (Q.unit 257423 500000 p) 15 +
  Q.const (-294345717919537) 295147905179352825856 * Q.cheb (Q.unit 257423 500000 p) 16

def harmonic (p : Q) : Q :=
  Q.global EdgeII.freeGram false false p

def pivot (p q r : Q) : Q :=
  Q.transverse Block.double EdgeII.inner 257423 500000 257423 500000 false false p q r

variable {w : ℕ} {x y z a b l : ℝ} {p q r : Q}

theorem price_valid (h : p.Valid w x y z a) :
    (price p).Valid w x y z (EdgeII.price a) := by
  have u := h.unit 257423 (by decide : 0 < 500000)
  have a0 := (Q.const_valid (-4752155175000705:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 0)
  have a1 := (Q.const_valid (2514612490228177:ℤ) (by decide : 0 < 72057594037927936)).mul (u.cheb 1)
  have a2 := (Q.const_valid (6016169228227717:ℤ) (by decide : 0 < 2305843009213693952)).mul (u.cheb 2)
  have a3 := (Q.const_valid (-5429694924425269:ℤ) (by decide : 0 < 9223372036854775808)).mul (u.cheb 3)
  have a4 := (Q.const_valid (-678892697106925:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 4)
  have a5 := (Q.const_valid (-8905488013590537:ℤ) (by decide : 0 < 4611686018427387904)).mul (u.cheb 5)
  have a6 := (Q.const_valid (-1460886087707607:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 6)
  have a7 := (Q.const_valid (-5823731518742267:ℤ) (by decide : 0 < 2305843009213693952)).mul (u.cheb 7)
  have a8 := (Q.const_valid (-2773517240330987:ℤ) (by decide : 0 < 1152921504606846976)).mul (u.cheb 8)
  have a9 := (Q.const_valid (-1134453146122641:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 9)
  have a10 := (Q.const_valid (-6804356682315791:ℤ) (by decide : 0 < 4611686018427387904)).mul (u.cheb 10)
  have a11 := (Q.const_valid (-8655218660052845:ℤ) (by decide : 0 < 9223372036854775808)).mul (u.cheb 11)
  have a12 := (Q.const_valid (-4825804496892081:ℤ) (by decide : 0 < 9223372036854775808)).mul (u.cheb 12)
  have a13 := (Q.const_valid (-8039644013373293:ℤ) (by decide : 0 < 36893488147419103232)).mul (u.cheb 13)
  have a14 := (Q.const_valid (-5347884887824391:ℤ) (by decide : 0 < 73786976294838206464)).mul (u.cheb 14)
  have a15 := (Q.const_valid (-2852502176417057:ℤ) (by decide : 0 < 590295810358705651712)).mul (u.cheb 15)
  have a16 := (Q.const_valid (-294345717919537:ℤ) (by decide : 0 < 295147905179352825856)).mul (u.cheb 16)
  convert ((((((((((((((((a0.add a1).add a2).add a3).add a4).add a5).add a6).add a7).add a8).add a9).add a10).add a11).add a12).add a13).add a14).add a15).add a16) using 1
  · rfl
  · norm_num [EdgeII.price]

theorem harmonic_valid (h : p.Valid w x y z a) :
    (harmonic p).Valid w x y z (Block.global EdgeII.freeGram false false a) := by
  exact Q.global_valid EdgeII.freeGram false false h

theorem pivot_valid (h : p.Valid w x y z a) (k : q.Valid w x y z b)
    (e : r.Valid w x y z l) :
    (pivot p q r).Valid w x y z (Block.transverse Block.double EdgeII.inner 0.514846 0.514846 false false a b l) := by
  have g := Q.transverse_valid Block.double EdgeII.inner (cx:=257423) (cy:=257423)
    (by decide : 0 < 500000) (by decide : 0 < 500000) false false h k e
  rw [show ((257423:ℕ):ℝ)/((500000:ℕ):ℝ) = 0.514846 by norm_num] at g
  exact g

#print axioms pivot_valid
#print axioms harmonic_valid
#print axioms price_valid
end

end D4.Credit.Triple.PureII
