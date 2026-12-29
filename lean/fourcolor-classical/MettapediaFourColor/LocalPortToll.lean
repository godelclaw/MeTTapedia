import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Algebra.BigOperators.Fin

/-!
# A charge passed between overlapping stars

At a directed edge, record the degree of the centre, then the
degree across it and three places to each side. Neighbour degrees
are truncated at seven. The two sides overlap at a five or a six.
Each adjustment reads just one ordered window. The sector correction
is used only when there is a pentagon across the sector.
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open Fin.NatCast

structure View where
  d : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

abbrev Rim (n : ℕ) := Fin n → ℕ
variable {n : ℕ} [NeZero n]

def view (w : Rim n) (i : Fin n) : View :=
  ⟨n,w i,w (i+1),w (i+2),w (i+3),w (i-1),w (i-2),w (i-3)⟩

namespace View

def flip (u : View) : View := ⟨u.d,u.e,u.x,u.y,u.z,u.a,u.b,u.c⟩

def base (j : ℕ) : ℤ :=
  if j == 56 then 8 else
  if j == 57 then 14 else
  if j == 65 then -8 else
  if j == 67 then 12 else
  if j == 75 then -14 else
  if j == 76 then -12 else
  0

def nearby (j : ℕ) : ℤ :=
  if j == 5565 || j == 5576 then -8 else
  if j == 5566 then -5 else
  if j == 5666 || j == 5767 then 10 else
  if j == 5667 then 7 else
  if j == 5676 || j == 5677 || j == 5777 then 4 else
  if j == 6555 || j == 7556 then 8 else
  if j == 6556 then 5 else
  if j == 6575 then 6 else
  if j == 6577 || j == 6667 || j == 7566 then -3 else
  if j == 6656 || j == 6757 then -10 else
  if j == 6657 then -7 else
  if j == 6677 || j == 7565 then -6 else
  if j == 7656 || j == 7657 || j == 7757 then -4 else
  if j == 7667 then 3 else
  0

def wider (j : ℕ) : ℤ :=
  if j == 655765 then 1 else
  if j == 656675 || j == 656676 || j == 656757 then 6 else
  if j == 656677 then 9 else
  if j == 656756 || j == 756656 || j == 756657 then 3 else
  if j == 765676 then 3 else
  if j == 656776 || j == 656777 || j == 666676 then -3 else
  if j == 666677 || j == 666767 || j == 667667 then -3 else
  if j == 676677 || j == 676767 || j == 755666 then -3 else
  if j == 756666 || j == 756675 || j == 766657 then -3 else
  if j == 657666 then 2 else
  if j == 765666 then -6 else
  0

def whole (j : ℕ) : ℤ :=
  if j == 6665667 || j == 6765667 || j == 76565676 then 3 else
  if j == 76566576 || j == 76656576 then 3 else
  if j == 6666567 then 12 else
  if j == 6666577 then 6 else
  if j == 6666657 then 4 else
  if j == 6666757 then -2 else
  if j == 6766566 then -6 else
  if j == 76565766 then 9 else
  0

def bend (j : ℕ) : ℤ :=
  if j == 65667 then 6 else
  if j == 65776 then 3 else
  if j == 66677 || j == 75667 || j == 76667 then -3 else
  0

def far (j : ℕ) : ℤ :=
  if j == 6675666 || j == 6676566 || j == 6676656 then -3 else
  if j == 7566675 then -3 else
  if j == 6676666 || j == 6676676 || j == 6776566 then 3 else
  if j == 7576656 || j == 7656667 then 3 else
  0

variable (v : View)

def inner := 1000*v.d + 100*v.x + 10*v.e + v.a

def outer := 100000*v.d + 10000*v.y + 1000*v.x + 100*v.e + 10*v.a + v.b

def full :=
  let t := 10000*v.d + 1000*v.e + 100*v.a + 10*v.b + v.c
  (if v.d = 7 then 10*t + v.z else t)*100 + 10*v.y + v.x

def bill : ℤ := base (10*v.d + v.e) +
  nearby (min v.inner v.flip.inner) + wider (min v.outer v.flip.outer) +
  whole (min v.full v.flip.full)

def side (d y x e a b c : ℕ) :=
  bend (10000*d + 1000*x + 100*e + 10*a + b) +
    far (if d = 6 then
      6000000 + 100000*e + 10000*a + 1000*b + 100*c + 10*y + x
    else 1000000*d + 100000*y + 10000*x + 1000*e + 100*a + 10*b + c)

/-- Signed payment across the corner from e to a. Reading the
same corner back from a reverses the sign. -/
def skew : ℤ :=
  side v.d v.y v.x v.e v.a v.b v.c - side v.d v.c v.b v.a v.e v.x v.y

def forward (t : ℕ) := if t = 5 then v.skew else 0

def fee (s t : ℕ) := v.bill + v.forward s + v.flip.forward t

def bound := v.bill + max v.skew 0 + max v.flip.skew 0

theorem fee_le (s t : ℕ) : v.fee s t ≤ v.bound := by
  unfold fee forward bound
  split_ifs <;> omega

/-- The excluded low runs. Two touching fives are permitted, even
at the centre of a window. On a seven the word 565565 uses
different disks from those used for 565665 and 566565, so the
first word is deliberately left in the domain. -/
def barred :=
  v.e == 5 && (
    (v.a != 7 && v.b != 7 && v.c != 7 &&
      v.x != 7 && v.y != 7 && v.z != 7) ||
    (v.d == 6 && v.a == 6 &&
      (v.b == 5 || (v.b == 6 && (v.c == 5 || (v.c == 6 && v.y == 5))))) ||
    (v.d == 7 && v.a == 6 && v.b != 7 &&
      ((v.c == 6 && v.z == 5) ||
        (v.c != 7 && (v.b == 6 || v.c == 6) && v.z == 6 && v.y == 5))))

end View

def clear (w : Rim n) := (List.finRange n).all fun i => !(view w i).barred

def total (w : Rim n) := ((List.finRange n).map fun i => (view w i).bill).sum

def mouths (w : Rim n) := ((List.finRange n).filter fun i => w i == 5).length

/-- A five with one partner costs three units, and any larger number of
partners costs just five. Each unit equals 14 in the payment scale. -/
def rent (d m : ℕ) := if d = 5 then min (3*m) 5 else 0

end FourColor.Augment.Local.Straight.Surround.Toll
