import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftLower
import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchSend

/-!
# The balanced cut protocol

Split the vertices into {0,1} and {2,3}. The four high selector bits
index the crossing edges. A single bit from Bob selects the odd side.
Alice reveals just the remaining selector on that side.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

abbrev Pair := Bool × Bool
abbrev Cut := Pair × Pair

def low (x : U) : Bool := x.val % 2 == 1
def high (x : U) : Pair := (x.val / 2 % 2 == 1, x.val / 4 == 1)
def pack (p : Pair) (a : Bool) : U :=
  Fin.ofNat 8 (a.toNat + 2*p.1.toNat + 4*p.2.toNat)

def cut (x : E) : Cut := (high x.1, high x.2)
def inner (s : Bool) (x : E) : Bool := if s then low x.1 else low x.2
def fill (c : Cut) (s b : Bool) : E := (pack c.1 (s && b),pack c.2 (!s && b))
def first (s a : Bool) : V := if s then (if a then 0 else 1) else (if a then 2 else 3)
def bad (h : U) (v : V) (z : E) := even (move v h ^^^ (view v z).1)
def side (h : U) (z : E) := bad h 0 z != bad h 1 z

theorem upper_bits : ∀ a b t x : U, high a = high b →
    high (x ^^^ (a &&& t)) = high (x ^^^ (b &&& t)) := by decide +kernel

theorem cut_known (x : E) (y : Column) (s b : Bool) :
    cut (read (fill (cut x) s b) y) = cut (read x y) := by
  have high_fill : ∀ (u : U) (a : Bool), high (pack (high u) a) = high u := by decide +kernel
  exact Prod.ext (upper_bits _ _ y.1.1 y.2.1 (high_fill x.1 (s && b)))
    (upper_bits _ _ y.1.2 y.2.2 (high_fill x.2 (!s && b)))

theorem signal (h : U) (x : E) (y : Column) :
    side h (read (fill (cut x) false false) y) = side h (read x y) := by
  have only_cut : ∀ a : U, ∀ z : E, side a z = side a (fill (cut z) false false) :=
    by decide +kernel
  exact (only_cut h _).trans ((congrArg (fun c => side h (fill c false false))
    (cut_known x y false false)).trans (only_cut h _).symm)

theorem star : ∀ (s a : Bool) (x : E),
    (view (first s a) (fill (cut x) s (inner s x))).1 = (view (first s a) x).1 :=
  by decide +kernel

theorem selected (s a : Bool) (x : E) (y : Column) :
    (view (first s a) (read (fill (cut x) s (inner s x)) y)).1 =
      (view (first s a) (read x y)).1 := by
  rw [reading,reading]
  simp only [read,plus,times,star]

theorem endpoint : ∀ h : U, ∀ z : E,
    bad h (first (side h z) (bad h (first (side h z) true) z)) z = true := by
  decide +kernel

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
