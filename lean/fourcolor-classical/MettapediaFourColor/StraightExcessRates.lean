import MettapediaFourColor.StraightIsolatedStates

/-!
# Prices for arbitrary clusters of vertices of degree at least seven
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Excess
open View

abbrev lawful (x : View) :=
  if x.m = 0 then
    let f : Index 0 → ℕ := ![x.b,x.c,x.r,x.l,x.a]
    Five f
  else
    let f : Index 1 → ℕ := ![x.b,x.c,x.r,x.m,x.l,x.a]
    Six f

def localViews : List View := samples.filter fun x => decide (lawful x)

/-- A pentagon which sees two further large neighbours opposite the centre
can be read conservatively as a six for the wheel test. -/
def masked (x : View) : Bool := x.m == 0 && x.r == 7 && x.l == 7

def project (x : View) : View :=
  {x with c := min 6 x.c, a := min 6 x.a,
          m := if masked x ∨ x.m = 7 ∧ (x.r = 7 ∨ x.l = 7) then 6 else x.m}

def correction (u : ℕ) : ℤ :=
  match u with
  | 76557 | 76567 => -8
  | 75567 | 77557 | 75667 | 77567 | 77667 => -17
  | 76657 | 76667 => -4
  | 76757 | 76767 => 3
  | 75767 => 1
  | 76777 => 4
  | 77777 => 8
  | 755667 => 6
  | _ => 0

def rate (x : View) : ℤ :=
  let u := min x.digits x.flip.digits
  if x.b = 7 then quote (project x) + correction u else
  match u with
  | 65776 | 67577 | 557776 | 657767 | 567776 | 657777 => -4
  | 67677 | 556776 | 655677 => -3
  | 67777 => -8
  | 557766 | 665577 => -6
  | 576577 | 657577 | 577577 => -2
  | _ => quote x

def side (x : View) (h : ℕ) : ℤ :=
  if (x.digits = 567776 ∧ h = 5) ∨ (x.digits = 656777 ∧ h = 6) then -2
  else sidePrice x.digits h

def angle (x : View) (h : ℕ) :=
  if x.b = 7 ∨ x.c = 7 then (0 : ℤ) else side x h - side x.next.flip h

def surcharge (a b : ℕ) : ℤ :=
  match a, b with
  | 765675, 76777 | 765675, 76757 | 765756, 765567 => 1
  | 765675, 76767 => 2
  | _, _ => 0

def risk (x : View) := (project x).digits == 765675

def offset (x y : View) : ℤ := if masked y && risk x then 5 else 0

def fee (x y : View) :=
  corner (project x) (project y) - offset x y - offset y.flip x.flip +
    max (surcharge x.digits y.digits) (surcharge y.flip.digits x.flip.digits)

def give (x y : View) :=
  rate x + angle x y.l - angle x.prev y.r - if x.c = 7 then fee x.next y.prev else 0

def total {n : ℕ} (f : Index n → ℕ) :=
  ∑ i, rate (atSite f i)

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
