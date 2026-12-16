import PaymentMerge

/-! Apply the charge inequality without reducing its coefficient word during
elaboration. The exact clipping and widening equalities are separate premises. -/
namespace D4.Seed

-- The four numerical charge modules import only Init and Lean. Use their
-- power instance at this boundary. Let the kernel compare it with the
-- Mathlib instance on a variable instead of unfolding a closed charge.
local notation "initPowTwo(" n ")" =>
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 n

theorem settle {c d w W b k D C N A B r : ℕ} {q z : ℤ} {x : Point} {V : ℝ}
    (ok : x.ok c d)
    (h : Rep W (x.list.map (Short.unit ((c:ℝ)/d))) 16 b ((C:ℤ)*z) ((N:ℝ)*V))
    (hw : 0 < W) (hf : Fits W b) (hb : Fits W (C*2^k))
    (hk : k < w) (hc : Fits w (2^k * 4^16 * 4^6)) (hn : 0 < N) (hb' : 0 < B)
    (hd : C*D=N) (hr : 2^k = r)
    (clipOK : clip w k 6 16 q = q)
    (eq : Unsigned.widen w W r 6 16 q = z)
    (charge : Spectral.uniformCharge w 16 (initPowTwo(k)) q * B ≤ (initPowTwo(16)) * D * A) :
    V ≤ (A:ℝ)/B := by
  rw [←hr] at eq
  let f := Short.unit ((c:ℝ)/d)
  exact target_bound (x:=f x.x) (y:=f x.y) (r:=f x.z)
    (u:=f x.u) (v:=f x.v) (t:=f x.t) (V:=V)
    (C:=C) (D:=D) (q:=q) (w:=w) (k:=k) (d:=16)
    h hw hf hb hk hc hn hb' hd clipOK
    (congrArg (fun v : ℤ => (C:ℤ)*v) eq.symm) charge (Point.unit_bound ok)

#print axioms settle
end D4.Seed
