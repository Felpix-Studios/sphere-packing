import SpinFactors

/-! Packed values carry an upper bound on the sum of absolute coefficients
of each component. A state supports arbitrary evaluations at legal coordinates. -/
namespace D4.Spin.Digits

structure State where
  v : Pair
  w : ℕ

def empty : State := ⟨zero,0⟩
def unit : State := ⟨base,1⟩

def wFirst (a b c A B D : ℕ) : ℕ :=
  (2*(a:ℤ)).natAbs * (2*A+9*A) + b*(4*B) + c*(4*D)

def wSecond (a b c AA BB DD AB AD BD : ℕ) : ℕ :=
  ((-4:ℤ)*a*(a-1:ℤ)).natAbs * AA +
  ((b:ℤ)*(b-1:ℤ)).natAbs * (20*BB) +
  ((c:ℤ)*(c-1:ℤ)).natAbs * (20*DD) +
  ((4:ℤ)*a*b).natAbs * (4*AB) +
  ((4:ℤ)*a*c).natAbs * (4*AD) +
  ((2:ℤ)*b*c).natAbs * (4*(4*BD))

def oneStep (p : Rad) (a b c : ℕ) (A B D : State) : State :=
  ⟨(first p a b c A.v.1 A.v.2 B.v.1 D.v.1 false,
    first p a b c A.v.2 A.v.1 B.v.2 D.v.2 true),
   wFirst a b c A.w B.w D.w⟩

def twoStep (p : Rad) (a b c : ℕ) (AA BB DD AB AD BD : State) : State :=
  ⟨(second p a b c AA.v.1 BB.v.1 DD.v.1 AB.v.1 AD.v.1 BD.v.1,
    second p a b c AA.v.2 BB.v.2 DD.v.2 AB.v.2 AD.v.2 BD.v.2),
   wSecond a b c AA.w BB.w DD.w AB.w AD.w BD.w⟩

def recStep (p : Rad) (a b c : ℕ) (A B D AA BB DD AB AD BD : State) : State :=
  let n : ℤ := a+b+c
  ⟨step p a b c A.v B.v D.v AA.v BB.v DD.v AB.v AD.v BD.v,
   (2*n-1).natAbs * wFirst a b c A.w B.w D.w +
     ((n-1)^2).natAbs * wSecond a b c AA.w BB.w DD.w AB.w AD.w BD.w⟩

noncomputable section

def Inv (p : Rad) (l r : ℤ) (s : State) (H : Func) : Prop :=
  ∃ F G : Func, Rep p l r s.v.1 s.w F ∧ Rep p (l-1) (r-1) s.v.2 s.w G ∧
    ∀ (x : Coord), x.Legal → ∀ z, F x z + x.J * G x z = H x z

variable {p : Rad} {l r : ℤ} {A B D AA BB DD AB AD BD : State} {X Y Z T U V : Func}

theorem Inv.empty (p : Rad) (l r : ℤ) : Inv p l r Digits.empty (fun _ _ => 0) :=
  ⟨_,_,Rep.zero p l r,Rep.zero p (l-1) (r-1),by intros; simp⟩

theorem Inv.unit (p : Rad) : Inv p 0 0 Digits.unit (fun _ _ => 1) :=
  ⟨_,_,Rep.one p,(Rep.zero p (-1) (-1)).coerce rfl rfl rfl (Nat.zero_le 1) (by intros; rfl),
   by intros; simp⟩

theorem Inv.first (a b c : ℕ)
    (ha : Inv p (l-1) (r-1) A X) (hb : Inv p (l-1) r B Y) (hd : Inv p l (r-1) D Z) :
    Inv p l r (oneStep p a b c A B D) (fun x z =>
      (a:ℂ)*x.A.m * X x z + (b:ℂ)*(x.B z).m * Y x z + (c:ℂ)*(x.D z).m * Z x z) := by
  obtain ⟨F,G,hf,hg,hfg⟩ := ha
  obtain ⟨H,I,hh,hi,hhi⟩ := hb
  obtain ⟨K,L,hk,hl,hkl⟩ := hd
  have f0 := hf.cr
  have g0 := hg.sq
  have h0 := hh.midB
  have k0 := hk.midD
  have f1 := hg.cr
  have h1 := hi.midB
  have k1 := hl.midD
  rw [sub_add_cancel,sub_add_cancel] at f0 f1
  rw [show l-1-1+2 = l by omega,show r-1-1+2 = r by omega] at g0
  rw [sub_add_cancel] at h0 k0 h1 k1
  have p0 := (((f0.sub g0).num (2*(a:ℤ))).add (h0.num b)).add (k0.num c)
  have p1 := (((f1.sub hf).num (2*(a:ℤ))).add (h1.num b)).add (k1.num c)
  refine ⟨_,_,p0,p1.coerce rfl rfl rfl ?_ (fun _ _ => rfl),?_⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (le_refl _)) (le_refl _)
  · intro x hx z
    dsimp only
    rw [← hfg x hx z,← hhi x hx z,← hkl x hx z,← hx.square]
    simp only [Coord.A, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    ring

end
end D4.Spin.Digits
