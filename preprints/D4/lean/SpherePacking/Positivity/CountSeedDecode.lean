import CountSeedMask
import SpinSix

/-!
# Decoding packed quartet and credit polynomials

`decode w k d z` reads the signed integer word z, with fields of width w,
in the six physical variables. The statement `decode_rep` uses the
clipped word `clip w k 6 d z`. This avoids any hypothesis on the input
and guarantees an absolute coefficient bound of 2^k.
-/

namespace D4.Seed
open Six

def powers : List Six.Exp := [⟨1,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,
  ⟨0,0,1,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,1,0⟩,⟨0,0,0,0,0,1⟩]

def parse (w k : ℕ) : List Six.Exp → ℕ → ℕ → Six.Poly
  | [], d, a => Six.scale (unpack w k 0 d a) Six.one
  | _::es, 0, a => Six.scale (unpack w k (es.length+1) 0 a) Six.one
  | e::es, d+1, a =>
    let t := bits w (es.length+1) d
    Six.bump e (parse w k (e::es) d (lo t a)) ++ parse w k es (d+1) (hi t a)
termination_by es d _ => (es.length,d)

def decode (w k d : ℕ) (z : ℤ) :=
  parse w k powers d (biased w k 6 d z)

variable (x y z u v r : ℝ) {w k : ℕ}

theorem parse_rep (hk : k < w) (es : List Six.Exp) (d a : ℕ) :
    Rep w (es.map (mono x y z u v r)) d (2^k)
      (unpack w k es.length d a) (Six.eval x y z u v r (parse w k es d a)) := by
  induction es generalizing d a with
  | nil =>
    rw [parse,eval_num,eval_one,mul_one]
    exact .nil (unpack_nil _ _ _ _)
  | cons e es ih =>
    induction d generalizing a with
    | zero =>
      rw [parse,eval_num,eval_one,mul_one]
      exact .zero (unpack_zero _ _ _ _)
    | succ d hd =>
      rw [parse,List.length_cons,unpack_succ hk]
      have app (p q : Six.Poly) : Six.eval x y z u v r (p++q) =
          Six.eval x y z u v r p + Six.eval x y z u v r q := by
        simp [Six.eval,Six.apply]
      rw [app,eval_bump]
      simpa only [List.map_cons,List.length_map,List.length_cons] using Rep.step
        (hd (lo (bits w (es.length+1) d) a)) (ih (d+1) (hi (bits w (es.length+1) d) a))

theorem decode_rep (hk : k < w) (d : ℕ) (word : ℤ) :
    Rep w [x,y,z,u,v,r] d (2^k) (clip w k 6 d word)
      (Six.eval x y z u v r (decode w k d word)) := by
  have H := parse_rep x y z u v r hk powers d (biased w k 6 d word)
  have E : powers.map (mono x y z u v r) = [x,y,z,u,v,r] := by simp [powers,mono]
  rw [E] at H
  exact H

#print axioms decode_rep
end D4.Seed
