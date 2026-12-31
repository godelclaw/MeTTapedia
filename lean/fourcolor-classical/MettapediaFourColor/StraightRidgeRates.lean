import MettapediaFourColor.StraightIsolatedStates

/-!
# Reading an edge between two large vertices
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

namespace Ridge
open View

/-- A ridge has no contact with a pentagon at either endpoint. -/
def Quiet {W : Type} (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ a, 7 ≤ G.degree a → ∀ b, G.Adj a b → 7 ≤ G.degree b →
    ∀ p, G.Adj a p → G.degree p ≠ 5

/-- Two consecutive large neighbours exclude a five at the centre
and at both flanks of the pair. -/
abbrev Flanks {n : ℕ} (f : Index n → ℕ) :=
  ∀ i, f i = 7 → f (i+1) = 7 → n ≠ 0 ∧ f (i-1) ≠ 5 ∧ f (i+1+1) ≠ 5

abbrev lawful (x : View) :=
  if x.m = 0 then
    let f : Index 0 → ℕ := ![x.b,x.c,x.r,x.l,x.a]
    Five f ∧ Flanks f
  else
    let f : Index 1 → ℕ := ![x.b,x.c,x.r,x.m,x.l,x.a]
    Six f ∧ Flanks f

def localViews : List View := samples.filter fun x => decide (lawful x)

/-- A different reading for the price comparison only. Keep the two
shared corners unchanged. View the immediate neighbours as at most
six and remove a consecutive large pair at the opposite position. -/
def project (x : View) : View :=
  {x with c := min 6 x.c, a := min 6 x.a,
          m := if x.m = 7 ∧ (x.r = 7 ∨ x.l = 7) then 6 else x.m}

def rate (x : View) : ℤ :=
  if x.b = 7 then quote (project x) else
  match min x.digits x.flip.digits with
  | 556776 => -3
  | 655677 => -2
  | 567776 => -4
  | _ => quote x

def side (x : View) (h : ℕ) : ℤ :=
  if x.digits = 567776 then
    if h = 5 then -2 else if h = 6 then 2 else 0
  else sidePrice x.digits h

def angle (x : View) (h : ℕ) :=
  if x.b = 7 ∨ x.c = 7 then (0 : ℤ) else side x h - side x.next.flip h

/-- Charge the two units at a joint occurrence, in either orientation. -/
def extra (x y : View) : ℤ :=
  if (x.digits = 776556 ∧ y.digits = 765756) ∨
     (x.digits = 765756 ∧ y.digits = 765567) then 2 else 0

def fee (x y : View) := corner (project x) (project y) + extra x y
def give (x y : View) :=
  rate x + angle x y.l - angle x.prev y.r - if x.c = 7 then fee x.next y.prev else 0

def total {n : ℕ} (f : Index n → ℕ) :=
  ∑ i, rate (atSite f i)

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
