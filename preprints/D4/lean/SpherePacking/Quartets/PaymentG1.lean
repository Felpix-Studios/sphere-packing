import PaymentStage
import PaymentNatural
import CreditDataG1
namespace D4.Pin.Charge.Quartet.G1
open Seed
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 16 word

theorem symChecked : Unsigned.sym 256 (2^240) 16 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 16 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G1
