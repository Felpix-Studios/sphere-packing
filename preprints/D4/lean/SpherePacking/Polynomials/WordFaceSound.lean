import WordFaceInput
import SieveSpinSound
import PaymentNatural

/-! A triangle embedded on edges 12, 13, 23. Each of the four triangles
occurs with all six edge orders in the orbit of the ordered vertices. -/
namespace D4.Quartet.Face
open Six Kernel.SpinLiteral Seed

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem verified {ts : List Nat} {z : ℤ} (h : verify ts z = true)
    (x y t u v w : ℝ) :
    Rep 256 [x,y,t,u,v,w] 16 (2^224) z (eval x y t u v w (decode 232 ts)) := by
  obtain ⟨p,e,s⟩ := Dense.tree_sound x y t u v w 4 ts
  simp only [verify,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,List.isEmpty_iff] at h
  rw [h.1.1] at e
  rw [show decode 232 [] = [] by rfl,List.append_nil] at e
  rw [← h.2,e]
  exact (s (h.1.2.trans (by decide))).weaken (h.1.2.trans (by decide))

theorem raise_eq (x y z u v w : ℝ) (p : Frac) :
    Frac.atR x y z u v w (raise p) = Formula.face p x y u := by
  change eval x y z u v w _ / (p.d:ℝ) = eval x y u 1 1 1 p.p / (p.d:ℝ)
  congr 1
  change eval x y z u v w (p.p.map (fun r => (⟨r.1.u,r.1.v,0,r.1.a,0,0⟩,r.2))) = _
  induction p.p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,eval_cons,mono,pow_zero,one_pow,mul_one,ih]

theorem mean_eq (x y z u v w : ℝ) (p : Frac) :
    Frac.atR x y z u v w (S4.avg3 (raise p)) = Tuple.mean (Formula.face p) x y u := by
  simp only [S4.avg3_eq,S4.avg2_eq,raise_eq,Tuple.mean]
  ring

theorem sum_eq {c d : ℕ} (hd : 0 < d) (p : Frac) (x y z u v w : ℝ) :
    let f := Short.unit ((c:ℝ)/d)
    Frac.atR (f x) (f y) (f z) (f u) (f v) (f w) (S4.sym4 (raise p)) =
      Frac.atR x y z u v w (Formula.faces (Formula.change₃ c d c d p)) / 4 := by
  dsimp only
  have e (x y z : ℝ) :
      Formula.face (Formula.change₃ c d c d p) x y z =
        Formula.face p (Short.unit ((c:ℝ)/d) x) (Short.unit ((c:ℝ)/d) y)
          (Short.unit ((c:ℝ)/d) z) := Formula.change₃_eq _ _ _ _ _ _ hd hd _
  simp only [S4.sym4_eq,mean_eq,Formula.faces_eq,Tuple.boundary,Tuple.mean,e]

theorem packed {p : Frac} {c d : ℕ} {ts : List Nat} {a b : ℤ} (hd : 0 < d)
    (den : p.d = 2^192) (cells : decode 232 ts = (raise p).p)
    (good : verify ts a = true) (total : Unsigned.sym 256 (2^224) 16 a = b)
    (x y z u v w : ℝ) :
    Rep 256 ([x,y,z,u,v,w].map (Short.unit ((c:ℝ)/d))) 16 (2^230) b
      ((6*2^192:ℝ)*Frac.atR x y z u v w (Formula.faces (Formula.change₃ c d c d p))) := by
  have h : Rotate.Represents 256 16 (2^224) a ((raise p).d:ℝ) (raise p) := by
    apply Rotate.raw_rep
    intro x y z u v w
    rw [← cells]
    exact verified good _ _ _ _ _ _
  let f := Short.unit ((c:ℝ)/d)
  have r := Unsigned.sym_rep (by decide) h (f x) (f y) (f z) (f u) (f v) (f w)
  rw [total,sum_eq (c:=c) hd p x y z u v w] at r
  change Rep _ _ _ _ _ ((24*(p.d:ℝ))*_) at r
  rw [den,Nat.cast_pow,Nat.cast_ofNat] at r
  convert r.weaken (e:=2^230) (by decide) using 1
  · rfl
  · ring

#print axioms verified
#print axioms sum_eq
#print axioms packed
end D4.Quartet.Face
