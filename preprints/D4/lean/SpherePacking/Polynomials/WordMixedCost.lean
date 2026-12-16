import CountQPass

/-! The mixed chamber has one variable with a possibly different cap,
and no averaging over its three coordinates. The mark multiplier is
shared between the two endpoints and is dealt with separately. -/
namespace D4.Credit.Triple.Mixed
open BernBlock D4.Credit.Triple.Pure

def cost (s : Pure.Dyadic) (w c b d : ℕ) :=
  let a := edge c d (Q.X w)
  let g := edge b d (Q.Y w)
  let f := edge b d (Q.Z w)
  let det := 1-Q.X w*Q.X w-Q.Y w*Q.Y w-Q.Z w*Q.Z w+2*Q.X w*Q.Y w*Q.Z w
  s.a.readXYZ w + a*s.b.readXYZ w + (g+f)*s.c.readXYZ w +
    (g*f)*s.d.readXYZ w + det*s.e.readXYZ w

def confirm (r : Tab) (w a q c b d k : ℕ) :=
  let P := r.xyz w
  Bridge.verify w a q d (interval c d) (interval b d) (interval b d) P.a P.d k

variable {w c b d a q k : ℕ} {x y z : ℝ} {s : Pure.Dyadic} {r : Tab}

theorem cost_valid (h : s.Good) (hd : 0 < d)
    (tri : Block.triangle ((c:ℝ)/d) ((b:ℝ)/d) x y z) :
    ∃ v, (cost s w c b d).Valid w x y z v ∧ 0 ≤ v := by
  obtain ⟨lx,rx,ly,ry,lz,rz,g⟩ := tri
  have A : 0 ≤ Physical.capSlack ((c:ℝ)/d) x :=
    mul_nonneg (by linarith only [lx]) (sub_nonneg.mpr rx)
  have B : 0 ≤ Physical.capSlack ((b:ℝ)/d) y :=
    mul_nonneg (by linarith only [ly]) (sub_nonneg.mpr ry)
  have C : 0 ≤ Physical.capSlack ((b:ℝ)/d) z :=
    mul_nonneg (by linarith only [lz]) (sub_nonneg.mpr rz)
  obtain ⟨ha,hb,hc,hd',he⟩ := h
  have p := ha x y z
  have q := hb x y z
  have r := hc x y z
  have t := hd' x y z
  have l := he x y z
  have f := cap_valid (w:=w) (x:=x) (y:=y) (z:=z) Q.x_valid c hd
  have u := cap_valid (w:=w) (x:=x) (y:=y) (z:=z) Q.y_valid b hd
  have v := cap_valid (w:=w) (x:=x) (y:=y) (z:=z) Q.z_valid b hd
  have e := (((s.a.validXYZ.add (f.mul s.b.validXYZ)).add
    ((u.add v).mul s.c.validXYZ)).add ((u.mul v).mul s.d.validXYZ)).add
      (det_valid.mul s.e.validXYZ)
  exact ⟨_,e,by positivity⟩

theorem nonneg (hd : 0 < d) (hc : c ≤ d) (hb : b ≤ d)
    (ok : confirm r w a q c b d k = true)
    (valid : BernBlock.Valid a .x d (interval c d) (interval b d) (interval b d) q)
    (tri : Block.triangle ((c:ℝ)/d) ((b:ℝ)/d) x y z) : 0 ≤ r.val x y z := by
  obtain ⟨lx,rx,ly,ry,lz,rz,g⟩ := tri
  have hc' : (c:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
  have hb' : (b:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hb)
  have legal : Six.Box.Legal x y z :=
    ⟨lx,rx.trans hc',ly,ry.trans hb',lz,rz.trans hb',g⟩
  obtain ⟨t,hx⟩ := hit hd lx rx
  obtain ⟨u,hy⟩ := hit hd ly ry
  obtain ⟨v,hz⟩ := hit hd lz rz
  exact Bridge.nonneg (w:=w) (a:=a) (q:=q) (r:=k) r.xyz_valid hd hx hy hz ok
    (valid legal hx hy hz)

theorem base_le {p : Q} {g : ℝ} {W : ℕ}
    (h : p.Valid w x y z g) (hs : s.Good) (hd : 0 < d)
    (hc : c ≤ d) (hb : b ≤ d)
    (eq : Q.same w (p - cost s w c b d) (r.xyz w) = true)
    (ok : confirm r W a q c b d k = true)
    (valid : BernBlock.Valid a .x d (interval c d) (interval b d) (interval b d) q)
    (tri : Block.triangle ((c:ℝ)/d) ((b:ℝ)/d) x y z) : 0 ≤ g := by
  obtain ⟨v,V,hv⟩ := cost_valid (w:=w) hs hd tri
  refine hv.trans (sub_nonneg.mp ?_)
  rw [(h.sub V).unique r.xyz_valid eq]
  exact nonneg hd hc hb ok valid tri

#print axioms cost_valid
#print axioms nonneg
#print axioms base_le
end D4.Credit.Triple.Mixed
