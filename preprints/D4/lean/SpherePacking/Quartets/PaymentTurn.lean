import SieveAffineStage

/-! Initialization and a single affine turn. The reversal of the implicit coordinate and
the innermost exchange are separated from the four remaining exchanges
and the affine substitution. Each equality is checked on its own. -/
namespace D4.Seed.Translate

def turnStart (w d a : Nat) : Nat :=
  Unsigned.adjacent w 0 4 d (Spectral.deep w 5 d a)

def initStart (w b d m : Nat) (z : Int) : Nat :=
  turnStart w d (Unsigned.enc w (budget b d m) 6 d z)

def initFinish (w b d m a : Nat) : Nat :=
  let M := budget b d m
  let q := Spectral.front w 4 1 d a
  Unsigned.enc w M 6 d (Spectral.raiseSlack w 6 m d (Unsigned.dec w M 6 d q))

theorem init_chain {w b d m p q : Nat} {z : Int}
    (hp : initStart w b d m z = p)
    (hq : initFinish w b d m p = q) :
    init w b d m z = q := by
  change initFinish w b d m (initStart w b d m z) = q
  rw [hp, hq]

#print axioms init_chain

def turnFinish (w b d : Nat) (l r : Int) (m a : Nat) : Nat :=
  let M := budget b d m
  let p := Spectral.front w 4 1 d a
  let q := horner w 6 l r d (Unsigned.dec w M 6 d p)
  Unsigned.exchange w 4 d (Unsigned.enc w M 6 d q)

theorem turn_chain {w b d m a p q : Nat} {l r : Int}
    (hp : turnStart w d a = p)
    (hq : turnFinish w b d l r m p = q) :
    turn w b d l r m a = q := by
  change turnFinish w b d l r m (turnStart w d a) = q
  rw [hp, hq]

#print axioms turn_chain
end D4.Seed.Translate

namespace D4.Seed.Stage
open Lean Elab Term Translate

elab "initStart% " w:num b:num d:num m:num id:ident : term => do
  return mkRawNatLit (initStart w.getNat b.getNat d.getNat m.getNat (← fetch id))

elab "turnStart% " w:num d:num id:ident : term => do
  let key ← resolveGlobalConstNoOverload id
  let some e := (← getConstInfo key).value? | throwError "literal definition required"
  let .lit (.natVal n) := e | throwError "natural literal required"
  return mkRawNatLit (turnStart w.getNat d.getNat n)
end D4.Seed.Stage
