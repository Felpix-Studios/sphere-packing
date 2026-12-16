import RadialLine
import RadialCorners
import RadialFree
import RadialData
import RadialTabSound

/-! Cost budget minus the exact original bid line, before the gap payment. -/
namespace D4.Radial.Cube
open Credit.Triple

noncomputable def balanceQ := balance 512 (diagonalTab.read 512) (cornerTab.read 512) (freeTab.read 512)

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem balance_checked : Q.same 512 balanceQ (moneyTab.read 512) = true := by decide +kernel

def Diagonal : Prop :=
  ∀ x y z, diagonalTab.value x y z = Kernel.diag MassData.massBank Spin.Sparse.table14 x

theorem money_valid (h : Diagonal) (x y z : ℝ) :
    moneyTab.value x y z = Costs.m2 - offer.line x y z := by
  have dg := diagonalTab.valid (w:=512) (x:=x) (y:=y) (z:=z)
  have ct := cornerTab.valid (w:=512) (x:=x) (y:=y) (z:=z)
  have ft := freeTab.valid (w:=512) (x:=x) (y:=y) (z:=z)
  have cc := Table.proves (corners_valid (Q.x_valid (x:=x) (y:=y) (z:=z))
    Q.y_valid Q.z_valid) cornerTab_ok
  have ff := Table.proves (free_valid (Q.x_valid (x:=x) (y:=y) (z:=z))
    Q.y_valid Q.z_valid) freeTab_ok
  rw [h x y z] at dg
  rw [cc] at ct
  rw [ff] at ft
  exact Table.proves (balance_valid dg ct ft) balance_checked

#print axioms balance_checked
#print axioms money_valid
end D4.Radial.Cube
