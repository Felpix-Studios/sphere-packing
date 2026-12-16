import CountColumns
import WordFaceStage
import SpinLiteral

namespace D4.Quartet.Face
open Kernel.SpinLiteral Six

def raise (p : Frac) : Frac :=
  ⟨p.p.map (fun r => (⟨r.1.u,r.1.v,0,r.1.a,0,0⟩,r.2)),p.d,p.pos⟩

end D4.Quartet.Face
