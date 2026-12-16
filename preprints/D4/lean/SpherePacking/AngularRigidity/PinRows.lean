import PinDirect

/-!
# Integer payload for the ambient tangent identity

Roots, antipodes and neighbors are packed. The proof checks all used
properties separately. Each site has nine oriented rows. Row zero represents
the singleton. The prices are invariant under the symmetries of the 24-cell:
seven values on classes of row pairs.
Paper: the tangent inequality, `pair:tangent`.
-/
namespace D4.Pin.Finite
abbrev I := Fin 24
abbrev H := Fin 9
abbrev C := Fin 4
abbrev A := Fin 5

def coord (i : I) (a : C) : ℤ :=
  (((135352597044286448830241857385706035633836059531333358170 : ℕ) >>> (2*(4*i.val+a.val))) % 4 : ℕ) - (1:ℤ)

def anti (i : I) : I :=
  ⟨((858949293449307062001231404156847171 : ℕ) >>> (5*i.val)) % 32 % 24, Nat.mod_lt _ (by decide)⟩

def near (i : I) (h : H) : I :=
  ⟨((7912432728674625937659311148566164895252610204852640235403970426665201234114097529531156459317537804353620229838584505153200306253059527999334283154296786404815432665062905296198470662256599707592423524347265499033514351020688097231178105224287955558950700486975327006960779981207648473397159716236066784544335451838483797120 : ℕ) >>> (5*(9*i.val+h.val))) % 32 % 24, Nat.mod_lt _ (by decide)⟩

def back (i : I) (h : H) : H :=
  ⟨((65601683038019394962471964047435361287078084714542520436097552220293276786615768823332070752083580243364989943032951880557073521776214950465499295907934919526898985228743513127168906782953418896274802384356549099106974121289415009079953304381300980580923543824 : ℕ) >>> (4*(9*i.val+h.val))) % 16 % 9, Nat.mod_lt _ (by decide)⟩

def dot (i j : I) : ℤ :=
  coord i 0 * coord j 0 + coord i 1 * coord j 1 +
  coord i 2 * coord j 2 + coord i 3 * coord j 3

/-- The price of two rows depends only on the inner products of their roots.
Write the rows as `{x,y}` and `{u,w}`, where `x = y` for a singleton, and put
`a = x·u`, `b = x·w`, `c = y·u`, `d = y·w`. The price is a function of the
number of singletons and of `a+b+c+d`, `ad+bc` and `a²+b²+c²+d²`, which do not
change when the ends of a row or the two rows are exchanged. Seven classes
are nonzero. -/
def tariff (n : ℕ) (s p q : ℤ) : ℕ :=
  if n = 1 then (if s = 4 ∧ p = 2 ∧ q = 4 then 24 else 0)
  else if n = 0 then
    if s = -6 ∧ p = 5 ∧ q = 10 then 18
    else if s = -3 ∧ p = -1 ∧ q = 7 then 17
    else if s = 3 ∧ p = -1 ∧ q = 7 then 11
    else if (s = 2 ∨ s = -2) ∧ p = 1 ∧ q = 2 then 3
    else if s = 0 ∧ p = -1 ∧ q = 2 then 2
    else 0
  else 0

def single (x y : I) : ℕ := if x = y then 1 else 0

def pair (x y u w : I) : ℕ :=
  tariff (single x y + single u w)
    (dot x u + dot x w + dot y u + dot y w)
    (dot x u * dot y w + dot x w * dot y u)
    (dot x u ^ 2 + dot x w ^ 2 + dot y u ^ 2 + dot y w ^ 2)

def price (i : I) (h : H) (j : I) (k : H) : ℕ :=
  pair i (near i h) j (near j k)

def cost (i j : I) : ℤ :=
  if i=j then 88 else if anti i = j then 280 else
  if dot i j = 1 then 204 else if dot i j = -1 then 84 else 56

def col (i : I) (h : H) (a : A) : ℤ :=
  if ha : a.val < 4 then
    dot i (near i h) * coord i ⟨a.val,ha⟩ - 2 * coord (near i h) ⟨a.val,ha⟩
  else 2

def target (i j : I) (a b : A) : ℤ :=
  if ha : a.val < 4 then
    if hb : b.val < 4 then
      let u : C := ⟨a.val,ha⟩
      let v : C := ⟨b.val,hb⟩
      8 * ((if a=b then dot i j else 0) - coord i v * coord j u) -
        if i=j then 96 * ((if a=b then 2 else 0) - coord i u * coord i v) else 0
    else 0
  else if b.val < 4 then 0 else 4 * cost i j

def nine (f : H → ℤ) :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def block (i j : I) (a b : A) : ℤ :=
  nine (fun h => nine (fun k => (price i h j k : ℤ) * col i h a * col j k b))

def BlockOK (i j : I) : Prop := ∀ a b : A, block i j a b = target i j a b

instance (i j : I) : Decidable (BlockOK i j) := by unfold BlockOK; infer_instance

end D4.Pin.Finite
