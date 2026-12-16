import SpinSecond
/-! Every node of the packed recurrence certifies the corresponding
weighted model coefficient. A missing predecessor is allowed exactly
when its scalar multiplier vanishes. -/
noncomputable section
namespace D4.Spin.Digits

def modelValue (n a b c : ℕ) : Func :=
  fun x z => weighted x.A (x.B z) (x.D z) n a b c

def Node (p : Rad) (a b c : ℕ) (P : State) : Prop :=
  Inv p ((a:ℤ)+b) ((a:ℤ)+c) P (modelValue (a+b+c) a b c)

def Input (p : Rad) (l r : ℤ) (P : State) (k : ℤ) (n a b c : ℕ) : Prop :=
  ∃ X, Inv p l r P X ∧ ∀ x z, k * X x z = (k:ℂ) * modelValue n a b c x z

variable {p : Rad} {a b c n : ℕ} {l r k : ℤ} {P : State}

theorem start (p : Rad) : Node p 0 0 0 unit := by
  obtain ⟨_,_,hf,hg,e⟩ := Inv.unit p
  exact ⟨_,_,hf,hg,fun x hx z => (e x hx z).trans (center_zero _ _ _).symm⟩

theorem Node.input (h : Node p a b c P) (k : ℤ) :
    Input p ((a:ℤ)+b) ((a:ℤ)+c) P k (a+b+c) a b c :=
  ⟨_,h,by intros; rfl⟩

theorem unused (hk : k = 0) : Input p l r empty k n a b c :=
  ⟨_,Inv.empty _ _ _,by simp [hk]⟩

private theorem scaled {u f g : ℂ} (h : u*f = u*g) (d : ℂ) : u*d*f = u*d*g := by
  rw [mul_right_comm, h,mul_right_comm]

variable {A B D AA BB DD AB AD BD : State}
set_option maxHeartbeats 1400000 in
theorem advance (a b c : ℕ) (hn : 1 ≤ a+b+c)
    (hA : Input p ((a:ℤ)+b-1) ((a:ℤ)+c-1) A a (a+b+c-1) (a-1) b c)
    (hB : Input p ((a:ℤ)+b-1) ((a:ℤ)+c) B b (a+b+c-1) a (b-1) c)
    (hD : Input p ((a:ℤ)+b) ((a:ℤ)+c-1) D c (a+b+c-1) a b (c-1))
    (hAA : Input p ((a:ℤ)+b-2) ((a:ℤ)+c-2) AA ((a:ℤ)*(a-1:ℤ)) (a+b+c-2) (a-2) b c)
    (hBB : Input p ((a:ℤ)+b-2) ((a:ℤ)+c) BB ((b:ℤ)*(b-1:ℤ)) (a+b+c-2) a (b-2) c)
    (hDD : Input p ((a:ℤ)+b) ((a:ℤ)+c-2) DD ((c:ℤ)*(c-1:ℤ)) (a+b+c-2) a b (c-2))
    (hAB : Input p ((a:ℤ)+b-2) ((a:ℤ)+c-1) AB (2*(a:ℤ)*b) (a+b+c-2) (a-1) (b-1) c)
    (hAD : Input p ((a:ℤ)+b-1) ((a:ℤ)+c-2) AD (2*(a:ℤ)*c) (a+b+c-2) (a-1) b (c-1))
    (hBD : Input p ((a:ℤ)+b-1) ((a:ℤ)+c-1) BD (2*(b:ℤ)*c) (a+b+c-2) a (b-1) (c-1)) :
    Node p a b c (recStep p a b c A B D AA BB DD AB AD BD) := by
  obtain ⟨_,pa,ea⟩ := hA
  obtain ⟨_,pb,eb⟩ := hB
  obtain ⟨_,pd,ed⟩ := hD
  obtain ⟨_,paa,eaa⟩ := hAA
  obtain ⟨_,pbb,ebb⟩ := hBB
  obtain ⟨_,pdd,edd⟩ := hDD
  obtain ⟨_,pab,eab⟩ := hAB
  obtain ⟨_,pad,ead⟩ := hAD
  obtain ⟨_,pbd,ebd⟩ := hBD
  have q := Inv.combine a b c (Inv.first a b c pa pb pd)
    (Inv.second a b c paa pbb pdd pab pad pbd)
  obtain ⟨F,G,hf,hg,e⟩ := q
  refine ⟨F,G,hf,hg,?_⟩
  intro x hx z
  rw [e x hx z]
  dsimp only [modelValue]
  rw [weighted_rec _ _ _ _ _ _ _ rfl hn,firstAt,secondAt]
  push_cast at ea eb ed eaa ebb edd eab ead ebd ⊢
  rw [scaled (ea x z),scaled (eb x z),scaled (ed x z),
      scaled (eaa x z),scaled (ebb x z),scaled (edd x z),
      scaled (eab x z),scaled (ead x z),scaled (ebd x z)]
  rfl

#print axioms advance
end D4.Spin.Digits
