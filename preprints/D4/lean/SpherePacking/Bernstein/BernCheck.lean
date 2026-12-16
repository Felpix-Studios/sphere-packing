import BernPack
import BernTree

/-! Break a large cover into independent reductions.
The task carries its exact axis order, domain and coefficient word. -/
namespace D4.BernBlock

structure Task where
  w : Nat
  a : Axis
  d : Nat
  I : Edge
  J : Edge
  K : Edge
  q : Nat

namespace Task

def test (t : Task) (fuel : Nat) := pass t.w fuel t.a t.d t.I t.J t.K t.q

def roll (t : Task) : Task :=
  ⟨t.w, t.a.next, t.d, t.J, t.K, t.I, t.q⟩

def left (t : Task) : Task :=
  ⟨t.w, t.a.next, 2*t.d, t.J.twice, t.K.twice, t.I.left, half t.w t.a.stride t.q false⟩

def right (t : Task) : Task :=
  ⟨t.w, t.a.next, 2*t.d, t.J.twice, t.K.twice, t.I.right, half t.w t.a.stride t.q true⟩

inductive Closed : Task → Prop
  | leaf {t : Task} (fuel : Nat) (ok : t.test fuel = true) : Closed t
  | shift {t : Task} (h : Closed t.roll) : Closed t
  | join {t : Task} (l : Closed t.left) (r : Closed t.right) : Closed t

end Task
end D4.BernBlock
