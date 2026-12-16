import SpinPackLists

/-!
# Compact arithmetic witnesses

The elaborator builds only a literal list of integer pairs. Its caller
must separately prove the result equals the arithmetic calculation.
-/

namespace D4.Kernel.Pack
open Lean

private def integer : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def emit (data : Grid) : Elab.Term.TermElabM Expr := do
  let t := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Int)
  let p := mkApp2 (mkConst ``Prod.mk [0,0]) (mkConst ``Nat) (mkConst ``Int)
  let mut chunks := #[]
  for xs in data.toChunks 128 do
    let ys := xs.map fun (k,z) => mkApp2 p (mkRawNatLit k) (integer z)
    chunks := chunks.push (← Lean.Meta.mkListLit t ys)
  let cells ← Lean.Meta.mkListLit (mkConst ``Grid) chunks.toList
  return mkApp2 (mkConst ``List.flatten [0]) t cells

end D4.Kernel.Pack
