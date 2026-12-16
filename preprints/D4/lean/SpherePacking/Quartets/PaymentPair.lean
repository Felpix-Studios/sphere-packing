import PaymentPairOps
import PaymentNatural
import CountComponents

/-!
# Pairing the four sites in three ways

The factor of two from orienting each disjoint pair stays outside
the integer sum until the rational equality.
-/
namespace D4.Seed.Unsigned
open Six Six.Frac Kernel.Fold
variable {w b d n : ℕ} {x y z u v t a : ℝ} {p : Poly} {q r : ℤ}

theorem moveLast_rep (hf : Fits w b)
    (h : Digits w [x,t,y,z,u,v] d b n a) :
    Digits w [x,y,z,u,v,t] d b (moveLast w d n) a := by
  have h1 := adjacent_rep hf [x] (x:=t) (y:=y) (xs:=[z,u,v]) h
  have h2 := adjacent_rep hf [x,y] (x:=t) (y:=z) (xs:=[u,v]) h1
  have h3 := adjacent_rep hf [x,y,z] (x:=t) (y:=u) (xs:=[v]) h2
  exact adjacent_rep hf [x,y,z,u] (x:=t) (y:=v) (xs:=[]) h3

theorem partners_rep (hf : Fits w b)
    (h : ∀ x y z u v t, Rep w [x,y,z,u,v,t] d b q (Six.eval x y z u v t p))
    (x y z u v t : ℝ) :
    Rep w [x,y,z,u,v,t] d (3*b) (partners w b d q)
      (Six.eval x t y z u v p + Six.eval y v x z u t p + Six.eval z u x y v t p) := by
  have H (x y z u v t : ℝ) :
      Digits w [x,y,z,u,v,t] d b (moveLast w d (enc w b 6 d q)) (Six.eval x t y z u v p) :=
    moveLast_rep hf (lift (h x t y z u v))
  have h3 := ((H x y z u v t).add (rel23_rep hf (H y x z u t v))).add
    (rel34_rep hf (rel23_rep hf (H z x y v t u)))
  rw [show b+b+b=3*b by omega] at h3
  exact h3.rep

theorem kfour_eval (p : Poly) (x y z u v t : ℝ) :
    atR x y z u v t (Formula.kfour p) =
      2 * (Six.eval x t y z u v p + Six.eval y v x z u t p + Six.eval z u x y v t p)
        / denom false false := by
  simp only [atR,Formula.kfour,k4,eval_num,Int.cast_ofNat,eval_all,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero,←add_assoc]
  congr 2
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_ <;>
    apply eval_permute <;> intro e <;> simp only [mono] <;> ring

theorem kfour_rep (hf : Fits w b)
    (h : ∀ x y z u v t, Rep w [x,y,z,u,v,t] d b q (Six.eval x y z u v t p))
    (eq : partners w b d q = r) (x y z u v t : ℝ) :
    Rep w [x,y,z,u,v,t] d (3*b) r
      (((denom false false:ℕ):ℝ)/2 * atR x y z u v t (Formula.kfour p)) := by
  have h₀ : (denom false false:ℝ) ≠ 0 := by exact_mod_cast (denom_pos false false).ne'
  rw [←eq,kfour_eval]
  convert partners_rep hf h x y z u v t using 1
  field_simp
#print axioms kfour_rep
end D4.Seed.Unsigned
