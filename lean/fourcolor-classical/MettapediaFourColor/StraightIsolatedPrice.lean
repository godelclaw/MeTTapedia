import MettapediaFourColor.StraightAngleLow

/-!
# A ledger for triangulations whose large vertices are independent
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

/-- Look from a low vertex along a dart. Read clockwise starting with
its target b. Use a zero opposite the target in a pentagon. -/
structure View where
  b : ℕ
  c : ℕ
  r : ℕ
  m : ℕ
  l : ℕ
  a : ℕ
deriving DecidableEq, Repr

namespace View

def atSite {n : ℕ} (f : Index n → ℕ) (i : Index n) : View :=
  ⟨f i, f (i+1), f (i+1+1), if n = 0 then 0 else f (i+1+1+1),
    f (i-1-1), f (i-1)⟩

def prev (x : View) : View :=
  if x.m = 0 then ⟨x.a,x.b,x.c,0,x.r,x.l⟩ else ⟨x.a,x.b,x.c,x.r,x.m,x.l⟩

def next (x : View) : View :=
  if x.m = 0 then ⟨x.c,x.r,x.l,0,x.a,x.b⟩ else ⟨x.c,x.r,x.m,x.l,x.a,x.b⟩

def flip (x : View) : View := ⟨x.b,x.a,x.l,x.m,x.r,x.c⟩

def size (x : View) := if x.m = 0 then 5 else 6

/-- Decimal notation keeps the exceptions legible. -/
def digits (x : View) :=
  let p := 100*x.b + 10*x.c + x.r
  (if x.m = 0 then 100*p else 1000*p + 100*x.m) + 10*x.l + x.a

/-- A five distributes 36 equally among its large neighbours.
A five without such a neighbour is counted separately through its
distance-two contacts. Sixes redistribute a small amount. -/
def quote (x : View) : ℤ :=
  if x.m = 0 then
    if x.b ≠ 7 then 0 else if 7 ∈ [x.c,x.r,x.l,x.a] then 18 else 36
  else match min x.digits x.flip.digits with
  | 556766 => -2
  | 557576 => -4
  | 557676 => -4
  | 567576 => -6
  | 567676 => -4
  | 655667 => -4
  | 755756 => 6
  | 755765 => -6
  | 756765 => -8
  | 757556 => 4
  | 757656 => 3
  | 765566 => 6
  | 765576 => 4
  | 765676 => 2
  | 765756 => 8
  | _ => 0

/-- Signed changes at the two ends of an angle, according to the
vertex h on the other side. -/
def sidePrice (u h : ℕ) : ℤ :=
  match u, h with
  | 55667, 7 => 1
  | 556676, 5 => -3
  | 556676, 7 => 4
  | 557666, 7 => -6
  | 56675, 6 => 1
  | 567557, 5 => -2
  | 567657, 7 => 2
  | 567676, 5 => -2
  | 655667, 6 => 4
  | 656767, 6 => -2
  | 657557, 7 => -6
  | 665567, 5 => -6
  | 66557, 7 => -4
  | 66576, 5 => -6
  | 66657, 7 => -6
  | 66675, 6 => 6
  | _, _ => 0

def tilt (x : View) (h : ℕ) :=
  sidePrice x.digits h - sidePrice x.next.flip.digits h

/-- At the triangle on two low vertices and a large one we use
both low views. Each of these starts by pointing at the large one. -/
def cornerPrice (u v : ℕ) : ℤ :=
  match u, v with
  | 75566, 756755 => -6
  | 75566, 756765 => -4
  | 755676, 767656 => 2
  | 755756, 765575 => 2
  | 755756, 765576 => 2
  | 755756, 765755 => -12
  | 755756, 765756 => -4
  | 755756, 765765 => -6
  | 755765, 76665 => -6
  | 755765, 76675 => 6
  | 755765, 76676 => 6
  | 75666, 756765 => -4
  | 756765, 76675 => 2
  | 756765, 76676 => 2
  | 75755, 75566 => 1
  | 757556, 765676 => 2
  | 75756, 755666 => 6
  | 765566, 766566 => -6
  | 765576, 767656 => -2
  | 765756, 765566 => -4
  | 765756, 765756 => -4
  | 76655, 75576 => 1
  | 766556, 765676 => 2
  | 766655, 76576 => 6
  | 766656, 765676 => -2
  | 767556, 765676 => 2
  | 767656, 765676 => -4
  | _, _ => 0

def key (x : View) := if x.m = 0 then x.digits*10 else x.digits

def corner (x y : View) : ℤ :=
  let l := x.digits
  let r := y.flip.digits
  if x.key < y.flip.key ∨ (x.key = y.flip.key ∧ y.key ≤ x.flip.key) then cornerPrice l y.digits
  else cornerPrice r x.flip.digits

def due (x y : View) :=
  if x.c = 7 then corner x.next y.prev else 0

def send (x y : View) :=
  quote x + tilt x y.l - tilt x.prev y.r - due x y

/-- At a large centre read consecutive low sites x and y. The
two shifts are grouped by their common edge. -/
def receive (x y : View) :=
  quote x + corner x y + tilt y x.c - tilt x.prev y.a

end View

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
