import FourCreditShortOps

/-! At the last variable, shifting the whole word once inserts exactly
the digits produced by the recursive algorithm. This statement also
holds for width zero and words wider than the expected number of bits. -/
namespace D4.Seed.Unsigned

private theorem last_bits (w d : Nat) : bits w 1 (d+1) = bits w 1 d + w := by
  change w * (slots 1 d + 1) = w * slots 1 d + w
  rw [Nat.mul_succ]

private theorem join_parts (w k b z : Nat) :
    join (k+w) (join w b (lo k z)) (hi k z) = join w b z := by
  have h : lo k z + 2^k * hi k z = z := by
    change (z &&& ((1 <<< k)-1)) + 2^k * (z >>> k) = z
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow,Nat.mod_add_div]
  have e (i p q : Nat) : join i p q = p + 2^i*q := by
    change p + (q <<< i) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm]
  rw [e,e,e,Nat.add_comm k w,Nat.pow_add,Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,h]

theorem bumpTail_last (w b j d z : Nat) :
    bumpTail w b 1 (bump w b 0 j) d z = join w b z := by
  induction d generalizing z with
  | zero => simp [bumpTail,bump]
  | succ d ih =>
    rw [bumpTail,ih,bump,last_bits]
    exact join_parts _ _ _ _

theorem raise_eq_bump (w b n j : Nat) :
    raise w b n j = bump w b n j := by
  induction n generalizing j with
  | zero => funext d z; simp [raise,bump]
  | succ n ih =>
    funext d z
    cases j with
    | zero => cases n <;> simp [raise,bump]
    | succ j =>
      cases n with
      | zero => rw [raise,bump,bumpTail_last]
      | succ n => rw [raise,bump,ih]

end D4.Seed.Unsigned

namespace D4.Seed

theorem short_eq (w s b j t : Nat) (z : Int) :
    shortcut w s b j t z = factor w s b j t z := by
  simp only [shortcut,shortFactor,factor,Unsigned.raise_eq_bump,Unsigned.timesVar]

theorem Plan.quick_eq_fixed (p : Plan) (w n s b t : Nat) (r : Nat → Int) :
    p.quick w n s b t r = p.fixed w n s b t r := by
  induction p generalizing t r with
  | term i c => cases t <;> rfl
  | add p q hp hq => rw [quick,fixed,hp,hq]
  | mul j p hp =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [quick,fixed,hp,shortFactor,Unsigned.raise_eq_bump,Unsigned.timesVar]
  | keep m p hp => rw [quick,fixed,hp]

namespace Run

theorem quickSource (w s b n : Nat) (r : List Int) (t : Nat) (p : Plan) :
    Run w s b n r t p (p.quick w 6 s b t (rvec n r)) :=
  (p.quick_eq_fixed w 6 s b t (rvec n r)).symm

theorem quickUp {w s b n t : Nat} {r : List Int} {p : Plan} {z : Int}
    (j : Nat) (a : Run w s b n r t p z) :
    Run w s b n r (t+1) (.mul j p) (shortcut w s b j t z) := by
  rw [short_eq]
  exact up j a

end Run
#print axioms Unsigned.raise_eq_bump
#print axioms Plan.quick_eq_fixed
#print axioms Run.quickSource
#print axioms Run.quickUp
end D4.Seed
