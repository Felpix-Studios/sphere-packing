import CreditChebOps

/-! Apply the same affine substitution to each of six variables. The
current variable is always the implicit last coordinate. Bring it to the
front, process it by Horner's rule, then return slack to the front. Six
turns restore the original order of the variables. -/
namespace D4.Seed
open Spectral
namespace Translate

def line (w n d : Nat) (l r z : Int) : Int :=
  Int.add (Int.mul l (lag w n d z)) (Int.mul r z)

def horner (w n : Nat) (l r : Int) : Nat → Int → Int
  | 0, z => z
  | d+1, z =>
    let k := bits w n d
    let p := horner w n l r d (low k z)
    Int.add (line w n d l r p) (join k 0 (high k z))

open Unsigned

def budget (b d m : Nat) : Nat := b*(2*m)^d*4^6

def init (w b d m : Nat) (z : Int) : Nat :=
  unpin w (budget b d m) d m z

def turn (w b d : Nat) (l r : Int) (m a : Nat) : Nat :=
  let M := budget b d m
  let p := front w 5 0 d (deep w 5 d a)
  let q := horner w 6 l r d (dec w M 6 d p)
  exchange w 4 d (enc w M 6 d q)

def restore (w d : Nat) (a : Nat) : Nat :=
  let p := adjacent w 4 0 d a
  let q := adjacent w 3 1 d p
  let r := adjacent w 2 2 d q
  let s := adjacent w 1 3 d r
  let t := adjacent w 0 4 d s
  deep w 5 d t

def finish (w b d m a : Nat) : Int :=
  dec w (budget b d m) 6 d (restore w d a)

end Translate

def affine (w b d : Nat) (l r : Int) (m : Nat) (z : Int) : Int :=
  let k := Translate.turn w b d l r m
  let a := Translate.init w b d m z
  Translate.finish w b d m (k (k (k (k (k (k a))))))

namespace Translate
theorem chain {w b d m a₀ a₁ a₂ a₃ a₄ a₅ a₆ : Nat} {z l r y : Int}
    (h₀ : init w b d m z = a₀)
    (h₁ : turn w b d l r m a₀ = a₁)
    (h₂ : turn w b d l r m a₁ = a₂)
    (h₃ : turn w b d l r m a₂ = a₃)
    (h₄ : turn w b d l r m a₃ = a₄)
    (h₅ : turn w b d l r m a₄ = a₅)
    (h₆ : turn w b d l r m a₅ = a₆)
    (h₇ : finish w b d m a₆ = y) :
    affine w b d l r m z = y := by
  simp only [affine,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

#print axioms chain
end Translate
end D4.Seed
