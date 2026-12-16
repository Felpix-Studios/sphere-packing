import SieveSpinCalc
import SpinLiteral
import CountSeedMonomial

/-! The signed word represents exactly the sum of the source monomials.
A term whose total degree is too high forces an excessive coefficient
bound. A finite traversal is accepted only when its input is exhausted. -/
namespace D4.Kernel.SpinLiteral.Dense
open Seed

lemma value_eq (a : Block) :
    a.value = ((a.pos:ℤ) - a.neg) * 2^a.off := by
  change (((a.pos <<< a.off : ℕ) : ℤ) - ((a.neg <<< a.off : ℕ) : ℤ)) = _
  simp [Nat.shiftLeft_eq, sub_mul]

lemma combine_value (a b : Block) : (combine a b).value = a.value + b.value := by
  let k := min a.off b.off
  rw [value_eq,value_eq,value_eq]
  change ((((a.pos <<< (a.off-k)) + (b.pos <<< (b.off-k)) : ℕ):ℤ) -
    (((a.neg <<< (a.off-k)) + (b.neg <<< (b.off-k)) : ℕ):ℤ))*2^k = _
  have ha : (2:ℤ)^(a.off-k) * 2^k = 2^a.off := by
    rw [← pow_add,Nat.sub_add_cancel (min_le_left _ _)]
  have hb : (2:ℤ)^(b.off-k) * 2^k = 2^b.off := by
    rw [← pow_add,Nat.sub_add_cancel (min_le_right _ _)]
  simp only [Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    sub_mul,add_mul,mul_assoc,ha,hb]
  ring

lemma offset_eq (i j k l m n : ℕ) :
    place i j k l m n = 256 * rank 16 [i,j,k,l,m,n] := by
  simp only [place,rank,List.length_cons,List.length_nil,rankStep]
  rfl

variable (x y z u v r : ℝ)

def Represents (a : Block) (p : Six.Poly) : Prop :=
  a.mass ≤ cutoff →
    Rep 256 [x,y,z,u,v,r] 16 a.mass a.value (Six.eval x y z u v r p)

lemma empty : Represents x y z u v r zero [] := by
  intro _
  have h : zero.value = 0 := by decide +kernel
  rw [h]
  exact Rep.empty _ _ _

lemma join {a b : Block} {p q : Six.Poly}
    (ha : Represents x y z u v r a p) (hb : Represents x y z u v r b q) :
    Represents x y z u v r (combine a b) (p++q) := by
  intro h
  change a.mass+b.mass ≤ cutoff at h
  have e : Six.eval x y z u v r (p++q) =
      Six.eval x y z u v r p + Six.eval x y z u v r q := by simp [Six.eval,Six.apply]
  rw [e,combine_value]
  exact (ha (by omega)).add (hb (by omega))

lemma key_sound (i j k l m n c : ℕ) :
    Represents x y z u v r (atKey i j k l m n c)
      [(⟨i,j,k,l,m,n⟩, (c:ℤ)-bias)] := by
  intro h
  have hd : i + (j + (k + (l + (m+n)))) ≤ 16 := by
    by_contra q
    have e : Nat.ble (i + (j + (k + (l + (m+n))))) 16 = false := by
      exact Bool.eq_false_iff.mpr fun h => q (Nat.ble_eq.mp h)
    change (bif Nat.ble (i + (j + (k + (l + (m+n))))) 16 then
      (c-bias)+(bias-c) else Nat.succ cutoff) ≤ cutoff at h
    rw [e,cond_false] at h
    omega
  have e : Nat.ble (i + (j + (k + (l + (m+n))))) 16 = true := Nat.ble_eq.mpr hd
  have b : (atKey i j k l m n c).mass = ((c:ℤ)-bias).natAbs := by
    change (bif Nat.ble (i + (j + (k + (l + (m+n))))) 16 then
      (c-bias)+(bias-c) else Nat.succ cutoff) = _
    rw [e,cond_true]
    omega
  have a : (atKey i j k l m n c).value =
      ((c:ℤ)-bias) <<< (256 * rank 16 [i,j,k,l,m,n]) := by
    rw [value_eq,Int.shiftLeft_eq,← offset_eq]
    rfl
  rw [a,b]
  have t := Rep.monomial 256 [x,y,z,u,v,r] [i,j,k,l,m,n] rfl 16
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using hd) ((c:ℤ)-bias)
  have hmono : Six.eval x y z u v r [(⟨i,j,k,l,m,n⟩, (c:ℤ)-bias)] =
      mon [x,y,z,u,v,r] [i,j,k,l,m,n] * ((c:ℤ)-bias : ℤ) := by
    simp [Six.eval,Six.apply,Six.mono,mon]
    ring
  rwa [hmono]

lemma atom_sound (t : ℕ) :
    Represents x y z u v r (atom t) [entry 232 t] :=
  key_sound x y z u v r _ _ _ _ _ _ _

lemma chunk_sound (n t : ℕ) :
    Represents x y z u v r (chunk n t) (segment 232 n t) := by
  induction n generalizing t with
  | zero => exact empty _ _ _ _ _ _
  | succ n ih =>
    rw [chunk,segment]
    split
    · exact empty _ _ _ _ _ _
    · exact join _ _ _ _ _ _ (atom_sound _ _ _ _ _ _ t) (ih _)

lemma tree_sound (n : ℕ) (ts : List ℕ) :
    ∃ p, decode 232 ts = p ++ decode 232 (tree n ts).2 ∧
      Represents x y z u v r (tree n ts).1 p := by
  induction n generalizing ts with
  | zero =>
    cases ts with
    | nil => exact ⟨[],rfl,empty _ _ _ _ _ _⟩
    | cons t ts =>
      exact ⟨segment 232 32 t,by simp [tree,decode],chunk_sound _ _ _ _ _ _ _ _⟩
  | succ n ih =>
    obtain ⟨p,e,h⟩ := ih ts
    obtain ⟨q,f,g⟩ := ih (tree n ts).2
    exact ⟨p++q, by rw [e,f,List.append_assoc]; rfl, join _ _ _ _ _ _ h g⟩

theorem sound {n : ℕ} {ts : List ℕ} {word : ℤ} (h : verify n ts word = true) :
    Rep 256 [x,y,z,u,v,r] 16 (2^240) word (Six.eval x y z u v r (decode 232 ts)) := by
  obtain ⟨p,e,s⟩ := tree_sound x y z u v r n ts
  simp only [verify,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,List.isEmpty_iff] at h
  rw [h.1.1] at e
  rw [show decode 232 [] = [] by rfl, List.append_nil] at e
  rw [← h.2,e]
  apply (s h.1.2).weaken
  rw [show (2:ℕ)^240 = cutoff by decide +kernel]
  exact h.1.2

#print axioms sound
end D4.Kernel.SpinLiteral.Dense
