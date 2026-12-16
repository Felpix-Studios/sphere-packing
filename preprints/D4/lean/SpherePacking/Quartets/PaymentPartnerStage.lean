import PaymentPairOps
import PaymentStage
namespace D4.Seed.Stage
open Lean Elab Term Unsigned
elab "partnerWord% " w:num b:num d:num z:ident : term => do
  return literal (partners w.getNat b.getNat d.getNat (← fetch z))
end D4.Seed.Stage
