import SpinSeries
import SpinWeightProof
import SpinLift

/-! Lifting an input monomial restores both length factors at once.
The matrix weight is already a bivariate polynomial. -/
namespace D4.Kernel.Pack
open Spin.Sparse
set_option maxHeartbeats 1600000

noncomputable section
variable {w i j a b l m : ℕ} {p q flip : Bool} {u v x : ℝ} {z : ℤ}

def normAt (u v : ℝ) (e : Heights) : ℝ :=
  (2*(1+u))^e.p * (2*(1-u))^e.q * ((2*(1+v))^e.r * (2*(1-v))^e.t)

theorem norm_rad (w : ℕ) (u v : ℝ) (h : Heights) :
    Rad w u v (h.p+h.q) (h.r+h.t) (4^(h.p+h.q+h.r+h.t))
      (norm w h.p h.q h.r h.t) (normAt u v h) := by
  have one := Rad.scalar w u v 1
  have X : Rad w u v 1 0 1 (code w 1 0 1) u := by
    simpa using Rad.mono (w:=w) (u:=u) (v:=v) 1 0 1
  have Y : Rad w u v 0 1 1 (code w 0 1 1) v := by
    simpa using Rad.mono (w:=w) (u:=u) (v:=v) 0 1 1
  have xu : Rad w u v 1 0 1 1 1 := by
    simpa using one.weaken (show 0 ≤ 1 by decide) (le_refl _) (le_refl _)
  have yv : Rad w u v 0 1 1 1 1 := by
    simpa using one.weaken (le_refl _) (show 0 ≤ 1 by decide) (le_refl _)
  have xp : Rad w u v 1 0 4 (2*(1+code w 1 0 1)) (2*(1+u)) := by
    simpa using (xu.add X).scale 2
  have xm : Rad w u v 1 0 4 (2*(1-code w 1 0 1)) (2*(1-u)) := by
    simpa [sub_eq_add_neg] using (xu.add (X.scale (-1))).scale 2
  have yp : Rad w u v 0 1 4 (2*(1+code w 0 1 1)) (2*(1+v)) := by
    simpa using (yv.add Y).scale 2
  have ym : Rad w u v 0 1 4 (2*(1-code w 0 1 1)) (2*(1-v)) := by
    simpa [sub_eq_add_neg] using (yv.add (Y.scale (-1))).scale 2
  change Rad _ _ _ _ _ _ (((2*(1+code w 1 0 1))^h.p * (2*(1-code w 1 0 1))^h.q) *
    ((2*(1+code w 0 1 1))^h.r * (2*(1-code w 0 1 1))^h.t)) _
  simpa [normAt,pow_add,mul_assoc] using
    ((xp.pow h.p).mul (xm.pow h.q)).mul ((yp.pow h.r).mul (ym.pow h.t))

def angular (A B C D : ℝ) (k : ℕ) : ℝ :=
  A^(k/4096) * B^(k/256%16) * C^(k/16%16) * D^(k%16)

theorem angular_eq {a b c d : ℕ} (h : a+b+c+d ≤ 14) (A B C D : ℝ) :
    angular A B C D (address a b c d) = A^a*B^b*C^c*D^d := by
  change A^((4096*a+(256*b+(16*c+d)))/4096) *
    B^((4096*a+(256*b+(16*c+d)))/256%16) *
    C^((4096*a+(256*b+(16*c+d)))/16%16) *
    D^((4096*a+(256*b+(16*c+d)))%16) = _
  congr 1 <;> first | omega | congr 1 <;> first | omega | congr 1 <;> first | omega | (congr 1; omega)

def atTerm (u v A B C D : ℝ) (l m i j : ℕ) (flip : Bool) (t : Item) : ℝ :=
  if flip then Six.eval v u A C B D (Six.liftTerm l m i j t)
  else Six.eval u v A B C D (Six.liftTerm l m i j t)

def atRow (u v A B C D : ℝ) (l m i j : ℕ) (flip : Bool) : ℝ :=
  if flip then Six.eval v u A C B D (Six.liftRow raw14 l m i j)
  else Six.eval u v A B C D (Six.liftRow raw14 l m i j)

theorem norm_atTerm (A B C D : ℝ) (t : Item)
    (h : t.1.a+t.1.b+t.1.c+t.1.d ≤ 14) :
    ((t.2:ℝ)*x * normAt u v (if flip then trans (ht l m i j t.1) else ht l m i j t.1)) *
      angular A B C D (key flip t.1) = x*atTerm u v A B C D l m i j flip t := by
  cases flip
  · simp only [key,atTerm,Bool.false_eq_true,ite_false,angular_eq h]
    simp only [Six.liftTerm,Six.eval_bump,Six.eval_num,Six.eval_prod,Six.eval_normFactor,
      Six.eval_X0,Six.eval_X1, Six.mono,pow_zero,normAt,ht]
    ring
  · simp only [key,atTerm,ite_true,angular_eq (show t.1.a+t.1.c+t.1.b+t.1.d ≤ 14 by omega)]
    simp only [Six.liftTerm,Six.eval_bump,Six.eval_num,Six.eval_prod,Six.eval_normFactor,
      Six.eval_X0,Six.eval_X1,Six.mono,pow_zero,normAt,ht,trans]
    ring

theorem lump_ok (g : Rad w u v a b (groupCost p q) z x)
    (A B C D : ℝ) {t : Item} (h : fits a b l m i j flip t = true) :
    Series w u v (angular A B C D) (lump w l m i j flip z t) (itemCost p q)
      (x*atTerm u v A B C D l m i j flip t) := by
  simp only [fits,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hdeg,hz⟩,hx⟩,hy⟩,hm⟩ := h
  let f := if flip then trans (ht l m i j t.1) else ht l m i j t.1
  have eq := (g.scale t.2).mul (norm_rad w u v f)
  have bound := eq.weaken (show a+(f.p+f.q) ≤ 8 by rw [← add_assoc]; exact hx)
    (show b+(f.r+f.t) ≤ 8 by rw [← add_assoc]; exact hy)
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hz) (Nat.pow_le_pow_right (by decide) hm))
  rw [← norm_atTerm A B C D t hdeg]
  exact Series.one bound _ _

theorem pull_ok (g : Rad w u v a b (groupCost p q) z x)
    (A B C D : ℝ) (h : sourceFits a b l m i j flip = true) :
    Series w u v (angular A B C D) (pull w l m i j flip z) (pieceCost p q)
      (x*atRow u v A B C D l m i j flip) := by
  simp only [sourceFits,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at h
  have e := Series.parts (f:=lump w l m i j flip z)
    (z:=fun t => x*atTerm u v A B C D l m i j flip t) (raw14 l m i j)
    (fun t ht => lump_ok g A B C D (h.2 t ht))
  have eq : ((raw14 l m i j).map (fun t => x*atTerm u v A B C D l m i j flip t)).sum =
      x*atRow u v A B C D l m i j flip := by
    cases flip <;> simp [atTerm,atRow,Six.liftRow,Six.eval_all,List.map_map,Function.comp_def,
      List.sum_map_mul_left]
  rw [eq] at e
  exact e.inc (Nat.mul_le_mul_right _ h.1)

#print axioms pull_ok
end
end D4.Kernel.Pack
