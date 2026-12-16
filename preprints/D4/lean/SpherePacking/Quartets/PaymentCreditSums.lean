import PaymentStage
import PaymentNatural
import PaymentG1
import CreditFlatTable

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace D4.Pin.Charge.Quartet.G2
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 12 word

theorem symChecked : Unsigned.sym 256 (2^240) 12 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 12 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G2

namespace D4.Pin.Charge.Quartet.G3
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 14 word

theorem symChecked : Unsigned.sym 256 (2^240) 14 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 14 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G3

namespace D4.Pin.Charge.Quartet.G4
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 12 word

theorem symChecked : Unsigned.sym 256 (2^240) 12 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 12 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G4

namespace D4.Pin.Charge.Quartet.G5
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 10 word

theorem symChecked : Unsigned.sym 256 (2^240) 10 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 10 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G5

namespace D4.Pin.Charge.Quartet.G6
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 8 word

theorem symChecked : Unsigned.sym 256 (2^240) 8 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 8 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G6

namespace D4.Pin.Charge.Quartet.G7
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 6 word

theorem symChecked : Unsigned.sym 256 (2^240) 6 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 6 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G7

namespace D4.Pin.Charge.Quartet.G8
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 4 word

theorem symChecked : Unsigned.sym 256 (2^240) 4 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 4 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G8

namespace D4.Pin.Charge.Quartet.G9
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 12 word

theorem symChecked : Unsigned.sym 256 (2^240) 12 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 12 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G9

namespace D4.Pin.Charge.Quartet.G10
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 10 word

theorem symChecked : Unsigned.sym 256 (2^240) 10 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 10 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G10

namespace D4.Pin.Charge.Quartet.G11
open Seed

noncomputable def symmetricWord : ℤ :=
  symWord% 256 1766847064778384329583297500742918515827483896875618958121606201292619776 6 word

theorem symChecked : Unsigned.sym 256 (2^240) 6 word = symmetricWord := by decide +kernel
theorem symmetric :
    Rotate.Represents 256 6 (24*2^240) symmetricWord (24*coeff.d) (S4.sym4 coeff) := by
  rw [←symChecked]
  exact Unsigned.sym_rep (by decide) (Rotate.raw_rep packed)

#print axioms symChecked
#print axioms symmetric
end D4.Pin.Charge.Quartet.G11
