import SpinCalls
noncomputable section
namespace D4.Spin.Digits

variable {p : Rad} {l r : ℤ} {AA BB DD AB AD BD : State} {X Y Z T U V : Func}

/-- The six second-order terms on one component. -/
theorem Rep.secondAux (a b c : ℕ) {x y z t u v : ℤ} {m n o i j k : ℕ}
    (ha : Rep p (l-2) (r-2) x m X) (hb : Rep p (l-2) r y n Y)
    (hd : Rep p l (r-2) z o Z) (he : Rep p (l-2) (r-1) t i T)
    (hf : Rep p (l-1) (r-2) u j U) (hg : Rep p (l-1) (r-1) v k V) :
    Rep p l r (second p a b c x y z t u v) (wSecond a b c m n o i j k)
      (fun q w =>
        (-4:ℂ)*a*(a-1:ℂ) * X q w +
        b*(b-1:ℂ) * (((q.U w)^2 + 4*w) * Y q w) +
        c*(c-1:ℂ) * (((q.V w)^2 + 4*w) * Z q w) +
        4*a*(b:ℂ) * (q.V w * T q w) -
        4*a*(c:ℂ) * (q.U w * U q w) +
        2*b*(c:ℂ) * (q.U w * (q.V w * V q w))) := by
  have a₁ := ha.upR.upL
  have b₁ := hb.diagB
  have d₁ := hd.diagD
  have e₁ := he.auxD.upL
  have f₁ := hf.auxB.upR
  have g₁ := hg.auxD.auxB
  simp only [sub_add_cancel] at a₁ b₁ d₁ e₁ f₁ g₁
  have h := (((((a₁.num ((-4:ℤ)*a*(a-1:ℤ))).add (b₁.num ((b:ℤ)*(b-1:ℤ)))).add
    (d₁.num ((c:ℤ)*(c-1:ℤ)))).add (e₁.num ((4:ℤ)*a*b))).sub (f₁.num ((4:ℤ)*a*c))).add
    (g₁.num ((2:ℤ)*b*c))
  refine h.coerce rfl rfl ?_ (le_refl _) ?_
  · rw [second,sw_add]
  · intro x z
    push_cast
    rfl

set_option maxHeartbeats 1200000 in
theorem Inv.second (a b c : ℕ)
    (ha : Inv p (l-2) (r-2) AA X) (hb : Inv p (l-2) r BB Y)
    (hd : Inv p l (r-2) DD Z) (he : Inv p (l-2) (r-1) AB T)
    (hf : Inv p (l-1) (r-2) AD U) (hg : Inv p (l-1) (r-1) BD V) :
    Inv p l r (twoStep p a b c AA BB DD AB AD BD)
      (fun x z =>
        a*(a-1:ℂ)*x.A.disc x.A * X x z +
        b*(b-1:ℂ)*(x.B z).disc (x.B z) * Y x z +
        c*(c-1:ℂ)*(x.D z).disc (x.D z) * Z x z +
        2*a*(b:ℂ)*x.A.disc (x.B z) * T x z +
        2*a*(c:ℂ)*x.A.disc (x.D z) * U x z +
        2*b*(c:ℂ)*(x.B z).disc (x.D z) * V x z) := by
  obtain ⟨_,_,a₁,a₂,ea⟩ := ha
  obtain ⟨_,_,b₁,b₂,eb⟩ := hb
  obtain ⟨_,_,d₁,d₂,ed⟩ := hd
  obtain ⟨_,_,e₁,e₂,ee⟩ := he
  obtain ⟨_,_,f₁,f₂,ef⟩ := hf
  obtain ⟨_,_,g₁,g₂,eg⟩ := hg
  rw [show l-2-1 = l-1-2 by omega] at a₂ b₂ e₂
  rw [show r-2-1 = r-1-2 by omega] at a₂ d₂ f₂
  refine ⟨_,_,Rep.secondAux a b c a₁ b₁ d₁ e₁ f₁ g₁,Rep.secondAux a b c a₂ b₂ d₂ e₂ f₂ g₂,?_⟩
  intro x hx z
  dsimp only
  rw [← ea x hx z,← eb x hx z,← ed x hx z,← ee x hx z,← ef x hx z,← eg x hx z,
    hx.aa,hx.bb,hx.dd,hx.ab,hx.ad,hx.bd]
  ring

variable {A B D : State}

theorem Inv.combine (a b c : ℕ)
    (h₁ : Inv p l r (oneStep p a b c A B D) X)
    (h₂ : Inv p l r (twoStep p a b c AA BB DD AB AD BD) Y) :
    Inv p l r (recStep p a b c A B D AA BB DD AB AD BD)
      (fun x z => (2*((a:ℂ)+b+c)-1) * X x z - ((a:ℂ)+b+c-1)^2 * Y x z) := by
  obtain ⟨_,_,f,g,ef⟩ := h₁
  obtain ⟨_,_,h,k,eh⟩ := h₂
  let n : ℤ := a+b+c
  refine ⟨_,_,(f.num (2*n-1)).sub (h.num ((n-1)^2)),
    (g.num (2*n-1)).sub (k.num ((n-1)^2)),?_⟩
  intro x hx z
  dsimp only [n]
  rw [← ef x hx z,← eh x hx z]
  push_cast
  ring

#print axioms Inv.first
#print axioms Inv.second
#print axioms Inv.combine
end D4.Spin.Digits
