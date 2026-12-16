import WordMixPqII
import WordMixQqII
import WordMixLoII
import WordMixHiII
import WordMixScalarII
import WordMixedBase
import WordSquaresExtraII
import CountPackedII
import CreditFoldIIMixed
import CreditFoldIISingle

namespace D4.Credit.Triple.MixII
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
open Tab Kernel.Fold
open Mixed (Od)

noncomputable def model : Mixed.Inputs where
  pq := pq
  qq := qq
  lo := lo
  hi := hi
  free := EdgeII.freeGram
  mult := Squares.ExtraII.s0
  b₀ := firstCap
  b₁ := lastCap
  eta := budget
  zeta := secondBudget
  rate := rate
  mix w := ⟨II.mixed w Xd Yd Zd,denom false true⟩
  single w := ⟨II.single w Xd Yd Zd,denom true true⟩
  fixed w := ⟨II.single w Od Od Od,denom true true⟩

theorem model_valid
    (hm : Kernel.SpinLiteral.II.mix = Kernel.expand Kernel.SpinII.raw false true)
    (hs : Kernel.SpinLiteral.II.self = Kernel.expand Kernel.SpinII.raw true true) :
    model.Valid EdgeII.bank Kernel.SpinII.bank Spin.Sparse.table14 Short.PriceII.V
      (EdgeII.η + EdgeII.eA) (EdgeII.ζ + EdgeII.eB) where
  pq := pq_valid
  qq := qq_valid
  lo := lo_valid
  hi := hi_valid
  free := rfl
  mult := Squares.ExtraII.s0_nonneg
  b₀ := firstCap_valid
  b₁ := lastCap_valid
  eta := budget_valid
  zeta := secondBudget_valid
  rate := rate_valid
  mix w x y z := by
    have e := Q.ofGood (denom_pos false true) (II.mixed_ok w Xd Yd Zd x y z 1 1 1)
    simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at e
    rw [mixed_eq hm] at e
    exact e
  single w x y z := by
    have e := Q.ofGood (denom_pos true true) (II.single_ok w Xd Yd Zd x y z 1 1 1)
    simp only [Degree.value,Xd,Yd,Zd,pow_one,pow_zero,mul_one,one_mul] at e
    rw [single_eq hs] at e
    exact e
  fixed w x y z := by
    have e := Q.ofGood (denom_pos true true) (II.single_ok w Od Od Od x y z 1 1 1)
    simp only [Degree.value,Od,pow_zero,mul_one] at e
    rw [single_eq hs] at e
    exact e

#print axioms model_valid

end D4.Credit.Triple.MixII
