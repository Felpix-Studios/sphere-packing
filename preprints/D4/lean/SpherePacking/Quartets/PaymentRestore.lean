import SieveAffineStage

/-! Restore the order of the six variables after the last affine turn.
We use the same five adjacent exchanges and final reversal as in
`Translate.finish`. Two intermediate words let the kernel check the three
equalities separately. The composition holds for arbitrary words. -/
namespace D4.Seed.Translate
open Unsigned

def restoreFirst (w d a : Nat) : Nat :=
  let p := adjacent w 4 0 d a
  let q := adjacent w 3 1 d p
  adjacent w 2 2 d q

def restoreNext (w d a : Nat) : Nat :=
  adjacent w 0 4 d (adjacent w 1 3 d a)

def restoreLast (w b d m a : Nat) : Int :=
  dec w (budget b d m) 6 d (Spectral.deep w 5 d a)

theorem restore_chain {w b d m a p q : Nat} {z : Int}
    (hp : restoreFirst w d a = p)
    (hq : restoreNext w d p = q)
    (hz : restoreLast w b d m q = z) :
    finish w b d m a = z := by
  change restoreLast w b d m (restoreNext w d (restoreFirst w d a)) = z
  rw [hp, hq, hz]

#print axioms restore_chain
end D4.Seed.Translate

namespace D4.Seed.Stage
open Lean Elab Term Translate

private def restoreInput (id : Syntax) : TermElabM Nat := do
  let key ← resolveGlobalConstNoOverload id
  let some e := (← getConstInfo key).value? | throwError "literal definition required"
  let .lit (.natVal n) := e | throwError "natural literal required"
  return n

elab "restoreFirst% " w:num d:num id:ident : term => do
  return mkRawNatLit (restoreFirst w.getNat d.getNat (← restoreInput id))

elab "restoreNext% " w:num d:num id:ident : term => do
  return mkRawNatLit (restoreNext w.getNat d.getNat (← restoreInput id))
end D4.Seed.Stage
