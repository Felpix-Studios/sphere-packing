import RadialQ
import CountQBasisSound

/-! Compatibility with the exact bid and the separation multiplier. -/
namespace D4.Radial.Cube
open Credit.Triple
open Six Frac

variable {x y z t u v : ℝ} {a b c : Q} {w : ℕ}

lemma blend_valid (h : a.Valid w x y z t) (g : b.Valid w x y z u)
    (k : c.Valid w x y z v) :
    (blend a b c).Valid w x y z (t*u+(1-t)*v) :=
  (h.mul g).add ((Q.one_valid.sub h).mul k)

lemma bb_valid (n i : ℕ) (h : a.Valid w x y z t) :
    (bb n i a).Valid w x y z ((n.choose i:ℝ) * t^(n-i)*(1-t)^i) :=
  ((h.pow _).scale _).mul ((Q.one_valid.sub h).pow i)

lemma quad_valid (m : Packed.Matrix) {p : Frac} (h : a.Valid w x y z (ev x y z p)) :
    (quad m a).Valid w x y z (ev x y z (m.quad (cheb p))) := by
  simp only [ev, Packed.Matrix.quad, form_eq, cheb_eq]
  exact Q.form_valid _ _ (fun i => h.cheb i) (fun i => h.cheb i)

lemma interval_valid (q : Charge) {p : Frac} (h : a.Valid w x y z (ev x y z p)) :
    (interval q a).Valid w x y z (ev x y z (q.interval p)) := by
  simp only [ev, Charge.interval, add_eq, mul_eq, sub_eq, num_eq, power_eq]
  push_cast
  exact (quad_valid q.A h).add ((Q.one_valid.sub (h.pow 2)).mul (quad_valid q.B h))

lemma bb_at (n i : ℕ) {p : Frac} (h : a.Valid w x y z (ev x y z p)) :
    (bb n i a).Valid w x y z (ev x y z (bern n i p)) := by
  simp only [ev,bern,times_eq,mul_eq,power_eq,sub_eq,num_eq,← mul_assoc]
  push_cast
  exact bb_valid n i h

lemma weight_valid (q : Charge) :
    (weight q (Q.Y w) (Q.Z w)).Valid w x y z (ev x y z q.weight) := by
  have g : (Q.Y w).Valid w x y z (ev x y z Radial.b) := by
    rw [(vars x y z).2.1]; exact Q.y_valid
  have k : (Q.Z w).Valid w x y z (ev x y z e) := by
    rw [(vars x y z).2.2]; exact Q.z_valid
  simp only [ev, Charge.weight, add_eq, mul_eq, weight]
  refine ((bb_at _ _ g).mul (bb_at _ _ k)).add ?_
  split
  · rw [num_eq, Nat.cast_zero]; exact Q.zero_valid
  · rw [mul_eq]; exact (bb_at _ _ g).mul (bb_at _ _ k)

lemma muls_valid (C : List Charge) {p : Frac} (h : a.Valid w x y z (ev x y z p)) :
    (muls a (Q.Y w) (Q.Z w) C).Valid w x y z (ev x y z (mulSum C p)) := by
  simp only [ev,mulSum,many_eq,List.map_map,Function.comp_def,Charge.payment,mul_eq]
  induction C with
  | nil => exact Q.zero_valid
  | cons q C ih =>
    rw [List.map_cons,List.sum_cons]
    exact ((interval_valid q h).mul (weight_valid q)).add ih

lemma locate_valid (side : Bool) :
    (locate side (Q.X w)).Valid w x y z (ev x y z (Radial.locate side)) := by
  have e := (vars x y z).1
  unfold ev at *
  cases side <;>
    simp only [Radial.locate,Bool.false_eq_true,if_false,if_true,add_eq,sub_eq,mul_eq,
      divide_eq _ _ _ _ _ _ _ (show 0 < 3 by decide),e,num_eq]
  · have r := ((Q.x_valid (x:=x) (y:=y) (z:=z) (w:=w)).scale 4).add Q.one_valid
    push_cast
    have m := r.div (show 0 < 3 by decide)
    push_cast at m
    exact m
  · have r := ((Q.x_valid (x:=x) (y:=y) (z:=z) (w:=w)).scale 8).sub (Q.num_valid 5)
    push_cast at *
    exact r

lemma radius_valid (h : a.Valid w x y z t) :
    (radius a).Valid w x y z (Tilt.radius t) := by
  have b := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) 2828427124746190097603378
    (show 0 < 1000000000000000000000000 by decide)
  have r := (Q.num_valid 2).add ((b.sub (Q.num_valid 2)).mul (Q.one_valid.sub h))
  push_cast at r
  exact r

lemma gap_valid :
    (gap (Q.X w) (Q.Y w) (Q.Z w)).Valid w x y z (Tilt.gap y z x) := by
  have e := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) 16
    (show 0 < 1000000000000000000000000 by decide)
  have l := radius_valid (Q.y_valid (w:=w) (x:=x) (y:=y) (z:=z))
  have r := radius_valid (Q.z_valid (w:=w) (x:=x) (y:=y) (z:=z))
  have v := (((((l.pow 2).add (r.pow 2)).sub (Q.num_valid 4)).add e).sub
    (((Q.x_valid.scale 2).mul l).mul r)).div (show 0 < 8 by decide)
  push_cast at v
  rw [Tilt.gap,Tilt.err,mul_one_div]
  exact v

theorem correction_valid (side : Bool) (w : ℕ) (C : List Charge) :
    (correction side w C).Valid w x y z
      (Tilt.gap y z x * ev x y z (mulSum C (Radial.locate side))) :=
  gap_valid.mul (muls_valid C (locate_valid side))

#print axioms correction_valid
end D4.Radial.Cube
