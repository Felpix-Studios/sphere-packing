import Init

/-! A finite check of the three tags on the six edges of a quartet.
Only the three distinct values of Band enter the check. -/
namespace D4.Pin.Charge.Quartet

inductive Band where
  | minus
  | loose
  | plus
  deriving DecidableEq, Repr

open Band

structure SixPack (α : Type) where
  x : α
  y : α
  z : α
  u : α
  v : α
  w : α
  deriving DecidableEq, Repr

namespace SixPack
variable {α : Type}
def list (s : SixPack α) := [s.x,s.y,s.z,s.u,s.v,s.w]
def sw1 (s : SixPack α) : SixPack α := ⟨s.x,s.u,s.v,s.y,s.z,s.w⟩
def sw2 (s : SixPack α) : SixPack α := ⟨s.y,s.x,s.z,s.u,s.w,s.v⟩
def sw3 (s : SixPack α) : SixPack α := ⟨s.x,s.z,s.y,s.v,s.u,s.w⟩
end SixPack

abbrev Pattern := SixPack Band

def cases19 : List Pattern := [
  ⟨plus,plus,plus,plus,plus,plus⟩,
  ⟨loose,plus,plus,plus,plus,plus⟩,
  ⟨minus,loose,loose,plus,plus,plus⟩,
  ⟨minus,loose,plus,plus,loose,minus⟩,
  ⟨minus,loose,plus,plus,loose,plus⟩,
  ⟨loose,loose,plus,plus,plus,plus⟩,
  ⟨loose,plus,plus,plus,plus,loose⟩,
  ⟨minus,loose,loose,loose,plus,minus⟩,
  ⟨minus,loose,loose,loose,plus,plus⟩,
  ⟨minus,loose,loose,plus,plus,loose⟩,
  ⟨minus,loose,plus,plus,loose,loose⟩,
  ⟨loose,loose,loose,plus,plus,plus⟩,
  ⟨loose,loose,plus,loose,plus,plus⟩,
  ⟨loose,loose,plus,plus,loose,plus⟩,
  ⟨minus,loose,loose,loose,loose,plus⟩,
  ⟨minus,loose,loose,loose,plus,loose⟩,
  ⟨loose,loose,loose,loose,plus,plus⟩,
  ⟨loose,loose,plus,plus,loose,loose⟩,
  ⟨loose,loose,loose,loose,loose,plus⟩]

def seed (t : Pattern) : Bool :=
  decide (plus ∉ t.list ∨ (t.y = minus ∧ t.u = minus) ∨
    (t.x = minus ∧ t.y = plus ∧ t.u = plus) ∨ t ∈ cases19)

def two (t : Pattern) := seed t || seed t.sw1
def three (t : Pattern) := two t || two t.sw2 || two t.sw1.sw2
def orbit (t : Pattern) :=
  three t || three t.sw3 || three t.sw2.sw3 || three t.sw1.sw2.sw3


private def check3 (p : Band → Bool) := p minus && p loose && p plus

private theorem all3 {p : Band → Bool} (h : check3 p = true) (a : Band) : p a = true := by
  rw [check3, Bool.and_eq_true,Bool.and_eq_true] at h
  cases a
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private def test (a b c : Band) :=
  check3 fun d => check3 fun e => check3 fun f => orbit ⟨a,b,c,d,e,f⟩
private theorem inv0 : test minus minus minus = true := by decide +kernel
private theorem inv1 : test minus minus loose = true := by decide +kernel
private theorem inv2 : test minus minus plus = true := by decide +kernel
private theorem inv3 : test minus loose minus = true := by decide +kernel
private theorem inv4 : test minus loose loose = true := by decide +kernel
private theorem inv5 : test minus loose plus = true := by decide +kernel
private theorem inv6 : test minus plus minus = true := by decide +kernel
private theorem inv7 : test minus plus loose = true := by decide +kernel
private theorem inv8 : test minus plus plus = true := by decide +kernel
private theorem inv9 : test loose minus minus = true := by decide +kernel
private theorem inv10 : test loose minus loose = true := by decide +kernel
private theorem inv11 : test loose minus plus = true := by decide +kernel
private theorem inv12 : test loose loose minus = true := by decide +kernel
private theorem inv13 : test loose loose loose = true := by decide +kernel
private theorem inv14 : test loose loose plus = true := by decide +kernel
private theorem inv15 : test loose plus minus = true := by decide +kernel
private theorem inv16 : test loose plus loose = true := by decide +kernel
private theorem inv17 : test loose plus plus = true := by decide +kernel
private theorem inv18 : test plus minus minus = true := by decide +kernel
private theorem inv19 : test plus minus loose = true := by decide +kernel
private theorem inv20 : test plus minus plus = true := by decide +kernel
private theorem inv21 : test plus loose minus = true := by decide +kernel
private theorem inv22 : test plus loose loose = true := by decide +kernel
private theorem inv23 : test plus loose plus = true := by decide +kernel
private theorem inv24 : test plus plus minus = true := by decide +kernel
private theorem inv25 : test plus plus loose = true := by decide +kernel
private theorem inv26 : test plus plus plus = true := by decide +kernel

theorem inventory (a b c d e f : Band) : orbit ⟨a,b,c,d,e,f⟩ = true := by
  have h : test a b c = true := by
    cases a <;> cases b <;> cases c
    · exact inv0
    · exact inv1
    · exact inv2
    · exact inv3
    · exact inv4
    · exact inv5
    · exact inv6
    · exact inv7
    · exact inv8
    · exact inv9
    · exact inv10
    · exact inv11
    · exact inv12
    · exact inv13
    · exact inv14
    · exact inv15
    · exact inv16
    · exact inv17
    · exact inv18
    · exact inv19
    · exact inv20
    · exact inv21
    · exact inv22
    · exact inv23
    · exact inv24
    · exact inv25
    · exact inv26
  unfold test at h
  exact all3 (all3 (all3 h d) e) f

#print axioms inventory
end D4.Pin.Charge.Quartet
