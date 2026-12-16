import CountQTab
import WordBernBridge
import BernCheckProof

/-! Five nonnegative polynomial weights on a physical triangle.
The proof works for arbitrary certified squares. It uses one identity
for the whole residual and another for its Bernstein change of basis. -/
namespace D4.Credit.Triple.Pure
open BernBlock

structure Dyadic where
  a : Squares.Packed
  b : Squares.Packed
  c : Squares.Packed
  d : Squares.Packed
  e : Squares.Packed

def Dyadic.Good (t : Dyadic) : Prop :=
  t.a.Nonnegative ∧ t.b.Nonnegative ∧ t.c.Nonnegative ∧
  t.d.Nonnegative ∧ t.e.Nonnegative

def edge (c d : ℕ) (x : Q) := (1+x)*(Q.const c d - x)

def cost (t : Dyadic) (w c d : ℕ) :=
  let x := Q.X w
  let y := Q.Y w
  let z := Q.Z w
  let a := edge c d x
  let b := edge c d y
  let f := edge c d z
  let g := 1-x*x-y*y-z*z+2*x*y*z
  (t.a.readXYZ w + (a+b+f)*t.b.readXYZ w + (a*b+b*f+f*a)*t.c.readXYZ w +
    (a*b*f)*t.d.readXYZ w + g*t.e.readXYZ w) / (6:ℕ)

def gap (line face : Tab) (t : Dyadic) (w c d u v : ℕ) :=
  Q.const u v - Tab.expr line face w - cost t w c d

def interval (c d : ℕ) : Edge := ⟨-(d:ℤ),c⟩

def confirm (r : Tab) (w a q c d k : ℕ) :=
  let I := interval c d
  let b := r.xyz w
  Bridge.verify w a q d I I I b.a b.d k

variable {w c d u v a q k : ℕ} {x y z : ℝ} {t : Dyadic} {r line face : Tab}

theorem cap_valid {p : Q} {val : ℝ} (h : p.Valid w x y z val) (c : ℕ) (hd : 0 < d) :
    (edge c d p).Valid w x y z (Physical.capSlack ((c:ℝ)/d) val) := by
  have e := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) (c:ℤ) hd
  rw [Int.cast_natCast] at e
  exact (Q.one_valid.add h).mul (e.sub h)

theorem det_valid :
    (1-Q.X w*Q.X w-Q.Y w*Q.Y w-Q.Z w*Q.Z w+2*Q.X w*Q.Y w*Q.Z w).Valid w x y z
      (Physical.det₃ x y z) := by
  have two : (2:Q).Valid w x y z 2 := by
    change (Q.num 2).Valid w x y z 2
    simpa only [Nat.cast_ofNat] using (Q.num_valid (w:=w) (x:=x) (y:=y) (z:=z) 2)
  exact (((Q.one_valid.sub (Q.x_valid.mul Q.x_valid)).sub (Q.y_valid.mul Q.y_valid)).sub
    (Q.z_valid.mul Q.z_valid)).add (((two.mul Q.x_valid).mul Q.y_valid).mul Q.z_valid)

theorem cost_valid (h : t.Good) (hd : 0 < d)
    (tri : Block.triangle ((c:ℝ)/d) ((c:ℝ)/d) x y z) :
    ∃ r, (cost t w c d).Valid w x y z r ∧ 0 ≤ r := by
  obtain ⟨lx,rx,ly,ry,lz,rz,g⟩ := tri
  have A : 0 ≤ Physical.capSlack ((c:ℝ)/d) x :=
    mul_nonneg (by linarith only [lx]) (sub_nonneg.mpr rx)
  have B : 0 ≤ Physical.capSlack ((c:ℝ)/d) y :=
    mul_nonneg (by linarith only [ly]) (sub_nonneg.mpr ry)
  have C : 0 ≤ Physical.capSlack ((c:ℝ)/d) z :=
    mul_nonneg (by linarith only [lz]) (sub_nonneg.mpr rz)
  obtain ⟨ha,hb,hc,hd',he⟩ := h
  have p := ha x y z
  have q := hb x y z
  have r := hc x y z
  have s := hd' x y z
  have l := he x y z
  have a := cap_valid (w:=w) (x:=x) (y:=y) (z:=z) Q.x_valid c hd
  have b := cap_valid (w:=w) (x:=x) (y:=y) (z:=z) Q.y_valid c hd
  have f := cap_valid (w:=w) (x:=x) (y:=y) (z:=z) Q.z_valid c hd
  have e := ((((t.a.validXYZ.add (((a.add b).add f).mul t.b.validXYZ)).add
    ((((a.mul b).add (b.mul f)).add (f.mul a)).mul t.c.validXYZ)).add
    (((a.mul b).mul f).mul t.d.validXYZ)).add (det_valid.mul t.e.validXYZ)).div
    (by decide : 0 < 6)
  exact ⟨_,e,by positivity⟩

theorem hit (hd : 0 < d) (lo : -1 ≤ x) (hi : x ≤ (c:ℝ)/d) :
    ∃ u, Six.Box.Hit ((interval c d).span d) x u := by
  obtain ⟨u,h,_⟩ := Six.Box.base_hit c d lo hi
  have i : (interval c d).span d = Six.Box.base c d := by
    simp only [interval,Edge.span,Six.Box.base]
    push_cast
    rw [neg_div,div_self (by positivity : (d:ℚ) ≠ 0)]
  exact ⟨u, i.symm ▸ h⟩

theorem nonneg (hd : 0 < d) (hc : c ≤ d) (ok : confirm r w a q c d k = true)
    (valid : BernBlock.Valid a .x d (interval c d) (interval c d) (interval c d) q)
    (tri : Block.triangle ((c:ℝ)/d) ((c:ℝ)/d) x y z) : 0 ≤ r.val x y z := by
  obtain ⟨lx,rx,ly,ry,lz,rz,g⟩ := tri
  have h : (c:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
  have legal : Six.Box.Legal x y z :=
    ⟨lx,rx.trans h,ly,ry.trans h,lz,rz.trans h,g⟩
  obtain ⟨u,hx⟩ := hit hd lx rx
  obtain ⟨v,hy⟩ := hit hd ly ry
  obtain ⟨b,hz⟩ := hit hd lz rz
  exact Bridge.nonneg (w:=w) (a:=a) (q:=q) (r:=k) r.xyz_valid hd hx hy hz ok
    (valid legal hx hy hz)

theorem third {p : D4.Tuple.Profile} {f : D4.Tuple.Face} {target : ℝ} {W : ℕ}
    (hv : 0 < v) (hd : 0 < d) (hc : c ≤ d) (cap : p.c = (c:ℝ)/d)
    (goal : target = (u:ℝ)/v)
    (L : line.Represents (Tab.piece p)) (F : face.Represents f) (T : t.Good)
    (eq : Q.same w (gap line face t w c d u v) (r.xyz w) = true)
    (ok : confirm r W a q c d k = true)
    (valid : BernBlock.Valid a .x d (interval c d) (interval c d) (interval c d) q) :
    p.Third f target := by
  intro x y z tri
  rw [cap] at tri
  obtain ⟨h,H,h₀⟩ := cost_valid (w:=w) T hd tri
  have g := Q.const_valid (w:=w) (x:=x) (y:=y) (z:=z) (u:ℤ) hv
  rw [Int.cast_natCast,← goal] at g
  have e := ((g.sub (Tab.expr_valid L F)).sub H).unique r.xyz_valid eq
  linarith only [h₀,e,nonneg hd hc ok valid tri]

#print axioms third
end D4.Credit.Triple.Pure
