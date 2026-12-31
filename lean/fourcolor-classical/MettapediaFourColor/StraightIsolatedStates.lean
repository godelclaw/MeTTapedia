import MettapediaFourColor.StraightIsolatedFees

/-!
# A marker for a pentagon without a large neighbour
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

namespace View

/-- At a spoke pointing to a large vertex, erase the marker for a
bare pentagon to recover the ordinary degree view. -/
def plain (x : View) : View :=
  {x with r := if x.r = 4 then 5 else x.r,
          m := if x.m = 4 then 5 else x.m,
          l := if x.l = 4 then 5 else x.l}

def label (x : View) (r m l : Bool) : View :=
  {x with r := if r then 4 else x.r, m := if m then 4 else x.m, l := if l then 4 else x.l}

def base := low.filter fun x => x.b == 7

/-- A bare neighbour can only occur two or three steps away from
the large centre. Its two flanks are sixes. The two sites at
distance two from it cannot be pentagons. -/
abbrev Allowed (x : View) (r m l : Bool) :=
  (r → x.r = 5 ∧ x.c = 6 ∧ x.m = 6 ∧ x.l ≠ 5) ∧
  (m → x.m = 5 ∧ x.r = 6 ∧ x.l = 6 ∧ x.c ≠ 5 ∧ x.a ≠ 5) ∧
  (l → x.l = 5 ∧ x.a = 6 ∧ x.m = 6 ∧ x.r ≠ 5)

def states : List View :=
  base ++ [⟨7,5,7,6,4,6⟩, ⟨7,6,4,6,6,6⟩, ⟨7,6,4,6,7,5⟩,
    ⟨7,6,4,6,7,6⟩, ⟨7,6,6,4,6,6⟩, ⟨7,6,6,6,4,6⟩, ⟨7,6,7,6,4,6⟩]

abbrev Reads (x : View) (r m l : Bool) :=
  let y := label x r m l
  y ∈ states ∧ y.plain = x ∧ (y.r = 4 ↔ r) ∧ (y.m = 4 ↔ m) ∧ (y.l = 4 ↔ l)

set_option maxRecDepth 32768
set_option Elab.async false

theorem classified :
    base.all fun x => decide (∀ r m l : Bool, Allowed x r m l → Reads x r m l) := by
  decide +kernel

theorem read_label {x : View} {r m l : Bool} (h : x ∈ low) (b : x.b = 7)
    (ok : Allowed x r m l) : Reads x r m l :=
  of_decide_eq_true (List.all_eq_true.mp classified x
    (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr b⟩)) r m l ok

abbrev stop (x : View) := x.r = 4 ∨ x.m = 4
abbrev start (x : View) := x.l = 4 ∨ x.m = 4

abbrev Link (x y : View) :=
  x.a = y.size ∧ x.size = y.c ∧ x.l = y.r ∧
    ¬ (stop x ∧ stop y) ∧ ¬ (start x ∧ start y)

def bill (x y : View) : ℤ :=
  receive x.plain y.plain + if stop x then 12 else 0

def potential (x : View) : ℤ :=
  match x.digits with
  | 75566 => -24
  | 755666 => 60
  | 75575 => -1
  | 756566 => 192
  | 756575 => 192
  | 756576 => 192
  | 75666 => -24
  | 756666 => 192
  | 756675 => 192
  | 756676 => 192
  | 75675 => -1
  | 756755 => 114
  | 756756 => 192
  | 756765 => 140
  | 756766 => 192
  | 75755 => -19
  | 75765 => -6
  | 76556 => -216
  | 76566 => -102
  | 76575 => -1
  | 765755 => -42
  | 76655 => -240
  | 76656 => -216
  | 76665 => -240
  | 76666 => -102
  | 76675 => -1
  | 76755 => -19
  | 76765 => -6
  | _ => 0

/-- A potential at the two ends of each step cancels around any
cycle. This bound suffices at every degree from thirteen on. -/
theorem amortised :
    states.all fun x => states.all fun y =>
      decide (Link x y → 13 * bill x y + potential x - potential y ≤ 252) := by
  decide +kernel

theorem step_bound {x y : View} (hx : x ∈ states) (hy : y ∈ states) (e : Link x y) :
    13 * bill x y + potential x - potential y ≤ 252 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp amortised x hx) y hy) e

end View

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
