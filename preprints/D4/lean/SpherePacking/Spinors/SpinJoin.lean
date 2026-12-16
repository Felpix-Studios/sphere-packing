import SpinCertificate

/-! Compose independently checked chunks without retaining intermediate
grids for every binary merge. -/
namespace D4.Kernel.Pack
set_option maxHeartbeats 1600000

theorem agrees_refl (p : Grid) : agrees p p = true := by
  induction p with
  | nil => rfl
  | cons x s ih => simp [agrees,ih]

variable {w b : ℕ} {p q : Bool} {L K : List Packed.Spin} {s t : List ℕ} {g h : Grid}

theorem Assembled.add (a : Assembled p q L g) (e : Assembled p q K h) :
    Assembled p q (L++K) (plus g h) := a.join e (agrees_refl _)

theorem Assembled.toGrid (a : Assembled p q L g) (eq : agrees g h = true) :
    Assembled p q L h := (agrees_eq eq) ▸ a

theorem Loaded.add (a : Loaded w b s g) (e : Loaded w b t h) :
    Loaded w b (s++t) (plus g h) := a.join e (agrees_refl _)

theorem Loaded.toGrid (a : Loaded w b s g) (eq : agrees g h = true) :
    Loaded w b s h := (agrees_eq eq) ▸ a

#print axioms Assembled.add
#print axioms Loaded.add
end D4.Kernel.Pack
