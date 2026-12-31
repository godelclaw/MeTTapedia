import MettapediaFourColor.StraightExcessSites

/-!
# Conservative wheel readings at a vertex with no high neighbour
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

def isolated := sites.filter fun x => x.c != 7 && x.a != 7

abbrev left (x : View) (l : Bool) := l → x.c = 5 ∧ x.r = 7
abbrev right (x : View) (r : Bool) := r → x.a = 5 ∧ x.l = 7

/-- Count a masked five only as a six. The adjacent readings must
acknowledge that change on their common edges as well. -/
def extend (x : View) (l r : Bool) : View :=
  {project x with c := if l then 6 else x.c, a := if r then 6 else x.a}

/-- The discount at the edge next to a masked pentagon can pay for a
changed price at the opposite edge. The two orientations use different
amounts because each site is billed with its following edge. -/
def reserve (x : View) (l r : Bool) : ℤ :=
  (if l && risk x.plain.flip then 5 else 0) -
    (if r && risk x.plain then 4 else 0)

def openStep (x y : View) (l r : Bool) : Prop :=
  let a := extend x l (masked y)
  let b := extend y (masked x) r
  View.Link a b ∧ weight (some x) (some y) ≤
    View.bill a b + reserve x l (masked y) - reserve y (masked x) r

instance (x y : View) (l r : Bool) : Decidable (openStep x y l r) := by
  unfold openStep
  infer_instance

set_option maxRecDepth 32768
set_option Elab.async false

private theorem each : isolated.all fun x => decide (∀ l r : Bool, left x l → right x r →
    extend x l r ∈ states) := by decide +kernel

theorem member {x : View} {l r : Bool} (hx : x ∈ isolated)
    (a : left x l) (b : right x r) : extend x l r ∈ states :=
  of_decide_eq_true (List.all_eq_true.mp each _ hx) l r a b

def transfers := isolated.all fun x => isolated.all fun y =>
  decide (View.Link x y → ∀ l r : Bool, left x l → right y r → openStep x y l r)

set_option maxHeartbeats 1000000 in
-- Compare the two edge prices for all possible neighbouring masks.
private theorem transfer : transfers := by decide +kernel

theorem pair {x y : View} {l r : Bool} (hx : x ∈ isolated) (hy : y ∈ isolated)
    (link : View.Link x y) (a : left x l) (b : right y r) : openStep x y l r :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp transfer x hx) y hy)
    link l r a b

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
