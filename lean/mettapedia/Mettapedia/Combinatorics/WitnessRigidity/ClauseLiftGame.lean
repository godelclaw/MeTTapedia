import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchSection

/-!
# Odd Tseitin clause search on the complete graph of order four

An edge vector consists of two triples. In low-bit order these are
(01,02,03) and (23,13,12). On each edge Bob has a first bit and a
slope, the XOR of his two bits. Alice selects a bit on every edge.

The charge is given by the bits at 1,2,3. The bit at 0 is uniquely
determined by odd total parity. The same convention encodes violations.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

abbrev U := Fin 8
abbrev E := U × U
abbrev V := Fin 4
abbrev Column := E × E
abbrev Label := V × U × U

def even (a : U) : Bool := a == 0 || a == 3 || a == 5 || a == 6

/-- Boundary map of the opposite triangle. -/
def bd (a : U) : U := if even a then a else a ^^^ 7

def total (h : U) (z : E) : U := h ^^^ (z.1 ^^^ bd z.2)

def plus (x y : E) : E := (x.1 ^^^ y.1, x.2 ^^^ y.2)
def times (x y : E) : E := (x.1 &&& y.1, x.2 &&& y.2)
def read (x : E) (y : Column) := plus y.2 (times x y.1)

/-- Translation by v on the Klein four group exchanges opposite edges
except those parallel to the translation. -/
def mask (v : V) : U := if v = 0 then 0 else if v = 1 then 6 else if v = 2 then 5 else 3

def view (v : V) (x : E) : E :=
  let d := mask v &&& (x.1 ^^^ x.2)
  (x.1 ^^^ d, x.2 ^^^ d)

/-- Translate a vertex set of odd size. Translate its three nonzero
bits by first materializing the bit at zero. -/
def move (v : V) (h : U) : U :=
  let a := if even h then 1 else 0
  let b := h.val % 2
  let c := h.val / 2 % 2
  let d := h.val / 4
  let pack := fun i j k : ℕ => Fin.ofNat 8 (i + 2*j + 4*k)
  if v = 0 then h else if v = 1 then pack a d c else if v = 2 then pack d a b else pack c b a

/-- A legal output gives a vertex, the three selectors there and the
three selected values, all in the translated order. -/
def Legal (h : U) (l : Label) (x : E) (y : Column) : Prop :=
  (view l.1 x).1 = l.2.1 ∧ (view l.1 (read x y)).1 = l.2.2 ∧
  even (move l.1 h ^^^ l.2.2) = true

/-- A signed weight, supported on the full graph and its triangles. -/
def weight (t : E) (r : U) : ℤ :=
  if t = (7,7) then
    if r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 then 2 else -1
  else if t = (0,7) then
    if even r then 0 else if r = 7 then -1 else 1
  else if t = (6,1) ∨ t = (5,2) ∨ t = (3,4) then
    if r = t.1 then -1 else if (r &&& t.2) = 0 then 1 else 0
  else 0

def score (h : U) (x : E) (y : Column) := weight y.1 (total h (read x y))

theorem back : ∀ (v : V) (x : E), view v (view v x) = x := by decide +kernel

theorem injective (v : V) : Function.Injective (view v) :=
  Function.LeftInverse.injective (g := view v) (back v)

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
