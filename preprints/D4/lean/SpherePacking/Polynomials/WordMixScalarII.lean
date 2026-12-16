import CountQBasisSound
import CountEdgeII

namespace D4.Credit.Triple.MixII
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
def rate (w : ℕ) : Q :=
  Q.const (-5346230225898429) 576460752303423488 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 0 +
  Q.const (4905414273750851) 144115188075855872 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 1 +
  Q.const (2688135028580555) 1152921504606846976 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 2 +
  Q.const (-2478561844083921) 36893488147419103232 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 3 +
  Q.const (785313475088193) 4611686018427387904 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 4 +
  Q.const (7370205514646945) 73786976294838206464 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 5 +
  Q.const (-6028478176213227) 73786976294838206464 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 6 +
  Q.const (5602539405859555) 147573952589676412928 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 7 +
  Q.const (-3288136545871095) 147573952589676412928 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 8 +
  Q.const (7350400323628455) 590295810358705651712 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 9 +
  Q.const (-4842895393019903) 590295810358705651712 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 10 +
  Q.const (6793222260968325) 590295810358705651712 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 11 +
  Q.const (-2662366494758447) 1180591620717411303424 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 12 +
  Q.const (5655593307205279) 590295810358705651712 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 13 +
  Q.const (-7726108897755425) 2361183241434822606848 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 14 +
  Q.const (8129375336536579) 2361183241434822606848 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 15 +
  Q.const (-4553763998609239) 1180591620717411303424 * Q.cheb (Q.unit 257423 500000 (Q.X w)) 16

theorem rate_valid (w : ℕ) (x y z : ℝ) :
    (rate w).Valid w x y z (Short.PriceII.V x) := by
  have u := (Q.x_valid (w:=w) (x:=x) (y:=y) (z:=z)).unit 257423 (by decide : 0 < 500000)
  have h0 := (Q.const_valid (-5346230225898429:ℤ) (by decide : 0 < 576460752303423488)).mul (u.cheb 0)
  have h1 := (Q.const_valid (4905414273750851:ℤ) (by decide : 0 < 144115188075855872)).mul (u.cheb 1)
  have h2 := (Q.const_valid (2688135028580555:ℤ) (by decide : 0 < 1152921504606846976)).mul (u.cheb 2)
  have h3 := (Q.const_valid (-2478561844083921:ℤ) (by decide : 0 < 36893488147419103232)).mul (u.cheb 3)
  have h4 := (Q.const_valid (785313475088193:ℤ) (by decide : 0 < 4611686018427387904)).mul (u.cheb 4)
  have h5 := (Q.const_valid (7370205514646945:ℤ) (by decide : 0 < 73786976294838206464)).mul (u.cheb 5)
  have h6 := (Q.const_valid (-6028478176213227:ℤ) (by decide : 0 < 73786976294838206464)).mul (u.cheb 6)
  have h7 := (Q.const_valid (5602539405859555:ℤ) (by decide : 0 < 147573952589676412928)).mul (u.cheb 7)
  have h8 := (Q.const_valid (-3288136545871095:ℤ) (by decide : 0 < 147573952589676412928)).mul (u.cheb 8)
  have h9 := (Q.const_valid (7350400323628455:ℤ) (by decide : 0 < 590295810358705651712)).mul (u.cheb 9)
  have h10 := (Q.const_valid (-4842895393019903:ℤ) (by decide : 0 < 590295810358705651712)).mul (u.cheb 10)
  have h11 := (Q.const_valid (6793222260968325:ℤ) (by decide : 0 < 590295810358705651712)).mul (u.cheb 11)
  have h12 := (Q.const_valid (-2662366494758447:ℤ) (by decide : 0 < 1180591620717411303424)).mul (u.cheb 12)
  have h13 := (Q.const_valid (5655593307205279:ℤ) (by decide : 0 < 590295810358705651712)).mul (u.cheb 13)
  have h14 := (Q.const_valid (-7726108897755425:ℤ) (by decide : 0 < 2361183241434822606848)).mul (u.cheb 14)
  have h15 := (Q.const_valid (8129375336536579:ℤ) (by decide : 0 < 2361183241434822606848)).mul (u.cheb 15)
  have h16 := (Q.const_valid (-4553763998609239:ℤ) (by decide : 0 < 1180591620717411303424)).mul (u.cheb 16)
  convert ((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16) using 1
  · rfl
  · norm_num [Short.PriceII.V]


def budget := Q.const 51503812253000138312677246517 590295810358705651712000000000000000
theorem budget_valid (w : ℕ) (x y z : ℝ) : budget.Valid w x y z (EdgeII.η + EdgeII.eA) := by
  have e := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) (51503812253000138312677246517:ℤ) (by decide : 0 < 590295810358705651712000000000000000)
  rw [show ((51503812253000138312677246517:ℤ):ℝ)/((590295810358705651712000000000000000:ℕ):ℝ) = EdgeII.η + EdgeII.eA by norm_num [EdgeII.η,EdgeII.eA]] at e
  exact e

def secondBudget := Q.const 4573413980806114522902076721 184467440737095516160000000000000000
theorem secondBudget_valid (w : ℕ) (x y z : ℝ) : secondBudget.Valid w x y z (EdgeII.ζ + EdgeII.eB) := by
  have e := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) (4573413980806114522902076721:ℤ) (by decide : 0 < 184467440737095516160000000000000000)
  rw [show ((4573413980806114522902076721:ℤ):ℝ)/((184467440737095516160000000000000000:ℕ):ℝ) = EdgeII.ζ + EdgeII.eB by norm_num [EdgeII.ζ,EdgeII.eB]] at e
  exact e

def firstCap := Q.const 70741 100000
theorem firstCap_valid (w : ℕ) (x y z : ℝ) : firstCap.Valid w x y z (0.70741) := by
  have e := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) (70741:ℤ) (by decide : 0 < 100000)
  rw [show ((70741:ℤ):ℝ)/((100000:ℕ):ℝ) = 0.70741 by norm_num ] at e
  exact e

def lastCap := Q.const 59407 100000
theorem lastCap_valid (w : ℕ) (x y z : ℝ) : lastCap.Valid w x y z (0.59407) := by
  have e := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) (59407:ℤ) (by decide : 0 < 100000)
  rw [show ((59407:ℤ):ℝ)/((100000:ℕ):ℝ) = 0.59407 by norm_num ] at e
  exact e

#print axioms rate_valid
#print axioms budget_valid
#print axioms secondBudget_valid
#print axioms firstCap_valid
#print axioms lastCap_valid

end D4.Credit.Triple.MixII
