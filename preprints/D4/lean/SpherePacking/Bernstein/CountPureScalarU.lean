import CountQBasisSound
import CountBanks
import CountEdgeU

namespace D4.Credit.Triple.PureU
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

noncomputable section

def price (p : Q) : Q :=
  Q.const (4019120107091517) 576460752303423488 * Q.cheb (Q.unit 503 1000 p) 0 +
  Q.const (-4538968101265081) 288230376151711744 * Q.cheb (Q.unit 503 1000 p) 1 +
  Q.const (638702898181831) 72057594037927936 * Q.cheb (Q.unit 503 1000 p) 2 +
  Q.const (-7153542984536095) 2305843009213693952 * Q.cheb (Q.unit 503 1000 p) 3 +
  Q.const (7191044604741595) 4611686018427387904 * Q.cheb (Q.unit 503 1000 p) 4 +
  Q.const (4699986078283673) 2305843009213693952 * Q.cheb (Q.unit 503 1000 p) 5 +
  Q.const (-1570547896802969) 2305843009213693952 * Q.cheb (Q.unit 503 1000 p) 6 +
  Q.const (-75124517514545) 72057594037927936 * Q.cheb (Q.unit 503 1000 p) 7 +
  Q.const (-5906339881623355) 4611686018427387904 * Q.cheb (Q.unit 503 1000 p) 8 +
  Q.const (-6197645663908337) 4611686018427387904 * Q.cheb (Q.unit 503 1000 p) 9 +
  Q.const (-3011779864171447) 2305843009213693952 * Q.cheb (Q.unit 503 1000 p) 10 +
  Q.const (-2488188567747421) 2305843009213693952 * Q.cheb (Q.unit 503 1000 p) 11 +
  Q.const (-7653495105602829) 9223372036854775808 * Q.cheb (Q.unit 503 1000 p) 12 +
  Q.const (-74412577510561) 144115188075855872 * Q.cheb (Q.unit 503 1000 p) 13 +
  Q.const (-172723882130199) 576460752303423488 * Q.cheb (Q.unit 503 1000 p) 14 +
  Q.const (-528998802522811) 4611686018427387904 * Q.cheb (Q.unit 503 1000 p) 15 +
  Q.const (-54120936631581) 1152921504606846976 * Q.cheb (Q.unit 503 1000 p) 16

def harmonic (p : Q) : Q :=
  Q.const (5474258884662323) 4722366482869645213696 * Q.zonal p 15 +
  Q.const (4901621813453907) 302231454903657293676544 * Q.zonal p 16

def pivot (p q r : Q) : Q :=
  Q.transverse Block.single EdgeU.pivot 503 1000 503 1000 false false p q r

variable {w : ℕ} {x y z a b l : ℝ} {p q r : Q}

theorem price_valid (h : p.Valid w x y z a) :
    (price p).Valid w x y z (EdgeU.price a) := by
  have u := h.unit 503 (by decide : 0 < 1000)
  have a0 := (Q.const_valid (4019120107091517:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 0)
  have a1 := (Q.const_valid (-4538968101265081:ℤ) (by decide : 0 < 288230376151711744)).mul (u.cheb 1)
  have a2 := (Q.const_valid (638702898181831:ℤ) (by decide : 0 < 72057594037927936)).mul (u.cheb 2)
  have a3 := (Q.const_valid (-7153542984536095:ℤ) (by decide : 0 < 2305843009213693952)).mul (u.cheb 3)
  have a4 := (Q.const_valid (7191044604741595:ℤ) (by decide : 0 < 4611686018427387904)).mul (u.cheb 4)
  have a5 := (Q.const_valid (4699986078283673:ℤ) (by decide : 0 < 2305843009213693952)).mul (u.cheb 5)
  have a6 := (Q.const_valid (-1570547896802969:ℤ) (by decide : 0 < 2305843009213693952)).mul (u.cheb 6)
  have a7 := (Q.const_valid (-75124517514545:ℤ) (by decide : 0 < 72057594037927936)).mul (u.cheb 7)
  have a8 := (Q.const_valid (-5906339881623355:ℤ) (by decide : 0 < 4611686018427387904)).mul (u.cheb 8)
  have a9 := (Q.const_valid (-6197645663908337:ℤ) (by decide : 0 < 4611686018427387904)).mul (u.cheb 9)
  have a10 := (Q.const_valid (-3011779864171447:ℤ) (by decide : 0 < 2305843009213693952)).mul (u.cheb 10)
  have a11 := (Q.const_valid (-2488188567747421:ℤ) (by decide : 0 < 2305843009213693952)).mul (u.cheb 11)
  have a12 := (Q.const_valid (-7653495105602829:ℤ) (by decide : 0 < 9223372036854775808)).mul (u.cheb 12)
  have a13 := (Q.const_valid (-74412577510561:ℤ) (by decide : 0 < 144115188075855872)).mul (u.cheb 13)
  have a14 := (Q.const_valid (-172723882130199:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 14)
  have a15 := (Q.const_valid (-528998802522811:ℤ) (by decide : 0 < 4611686018427387904)).mul (u.cheb 15)
  have a16 := (Q.const_valid (-54120936631581:ℤ) (by decide : 0 < 1152921504606846976)).mul (u.cheb 16)
  convert ((((((((((((((((a0.add a1).add a2).add a3).add a4).add a5).add a6).add a7).add a8).add a9).add a10).add a11).add a12).add a13).add a14).add a15).add a16) using 1
  · rfl
  · norm_num [EdgeU.price]

theorem harmonic_valid (h : p.Valid w x y z a) :
    (harmonic p).Valid w x y z (EdgeU.harmonic a) := by
  have g15 := (Q.const_valid (5474258884662323:ℤ) (by decide : 0 < 4722366482869645213696)).mul (h.zonal 15)
  have g16 := (Q.const_valid (4901621813453907:ℤ) (by decide : 0 < 302231454903657293676544)).mul (h.zonal 16)
  convert g15.add g16 using 1
  · rfl
  · norm_num [EdgeU.harmonic,EdgeU.weight15,EdgeU.weight16]

theorem pivot_valid (h : p.Valid w x y z a) (k : q.Valid w x y z b)
    (e : r.Valid w x y z l) :
    (pivot p q r).Valid w x y z (Block.transverse Block.single EdgeU.pivot 0.503 0.503 false false a b l) := by
  have g := Q.transverse_valid Block.single EdgeU.pivot (cx:=503) (cy:=503)
    (by decide : 0 < 1000) (by decide : 0 < 1000) false false h k e
  rw [show ((503:ℕ):ℝ)/((1000:ℕ):ℝ) = 0.503 by norm_num] at g
  exact g

#print axioms pivot_valid
#print axioms harmonic_valid
#print axioms price_valid
end

end D4.Credit.Triple.PureU
