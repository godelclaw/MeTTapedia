import MettapediaFourColor.StraightExcessRates

/-!
# Each marked site has both an exact and a projected reading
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

def toward := localViews.filter fun x => x.b == 7

def sites : List View :=
  toward ++ [⟨7,5,7,6,4,6⟩, ⟨7,6,4,6,6,6⟩, ⟨7,6,4,6,6,7⟩, ⟨7,6,4,6,7,5⟩,
    ⟨7,6,4,6,7,6⟩, ⟨7,6,4,6,7,7⟩, ⟨7,6,6,4,6,6⟩, ⟨7,6,6,4,6,7⟩,
    ⟨7,6,6,6,4,6⟩, ⟨7,6,7,6,4,6⟩, ⟨7,7,6,4,6,6⟩, ⟨7,7,6,4,6,7⟩,
    ⟨7,7,6,6,4,6⟩, ⟨7,7,7,6,4,6⟩]

abbrev ReadMark (x : View) (r m l : Bool) :=
  let y := label x r m l
  y ∈ sites ∧ y.plain = x ∧ (y.r = 4 ↔ r) ∧ (y.m = 4 ↔ m) ∧
  (y.l = 4 ↔ l) ∧ (project y).plain = project x ∧ ((project y).m = 4 ↔ m)

set_option maxRecDepth 32768
set_option Elab.async false

private theorem markers :
    toward.all fun x => decide (∀ r m l : Bool, Allowed x r m l → ReadMark x r m l) := by
  decide +kernel

theorem read_mark {x : View} {r m l : Bool} (h : x ∈ localViews) (b : x.b = 7)
    (ok : Allowed x r m l) : ReadMark x r m l :=
  of_decide_eq_true (List.all_eq_true.mp markers x
    (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr b⟩)) r m l ok

private theorem image : sites.all fun v => decide (
    project v ∈ states ∧ ((project v).size = 5 → v.plain.size = 5) ∧
    ((project v).stop ↔ v.stop) ∧ ((project v).start ↔ v.start) ∧ (v.plain.size = v.size) ∧
    (masked v → v.l = 7 ∧ v.r = 7)) := by
  decide +kernel

theorem image_ok {v : View} (mem : v ∈ sites) :
    project v ∈ states ∧ ((project v).size = 5 → v.plain.size = 5) ∧
    ((project v).stop ↔ v.stop) ∧ ((project v).start ↔ v.start) ∧ (v.plain.size = v.size) ∧
    (masked v → v.l = 7 ∧ v.r = 7) :=
  of_decide_eq_true (List.all_eq_true.mp image v mem)

/-- High neighbours mark the start of an interval, with no low-site marks. -/
def blank : View := ⟨7,6,6,6,6,6⟩

theorem blank_mem : blank ∈ sites := by decide +kernel

abbrev Slot := Option View

def slots : List Slot := none :: sites.map some

def legal : Slot → Slot → Bool
  | none, none => true
  | some x, none => x.a == 7
  | none, some y => y.c == 7
  | some x, some y => decide (View.Link x y)

def weight : Slot → Slot → ℤ
  | none, _ => 0
  | some x, y => rate x.plain + (match y with
      | none => 0
      | some v => fee x.plain v.plain) + if x.stop then 12 else 0

def five : Slot → Bool
  | some x => x.m == 0
  | none => false

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
