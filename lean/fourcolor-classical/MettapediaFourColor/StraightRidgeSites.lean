import MettapediaFourColor.StraightRidgeRates

/-!
# Each marked site has both an exact and a projected reading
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

def toward := localViews.filter fun x => x.b == 7

def sites : List View :=
  toward ++ [⟨7,5,7,6,4,6⟩, ⟨7,6,4,6,6,6⟩, ⟨7,6,4,6,6,7⟩, ⟨7,6,4,6,7,5⟩,
    ⟨7,6,4,6,7,6⟩, ⟨7,6,4,6,7,7⟩, ⟨7,6,6,4,6,6⟩, ⟨7,6,6,4,6,7⟩,
    ⟨7,6,6,6,4,6⟩, ⟨7,6,7,6,4,6⟩, ⟨7,7,6,4,6,6⟩, ⟨7,7,6,4,6,7⟩,
    ⟨7,7,6,6,4,6⟩, ⟨7,7,7,6,4,6⟩]

def cool (x : View) := 6 ≤ x.size ∧ x.a ≠ 5 ∧ x.c ≠ 5

instance decCool (x : View) : Decidable (cool x) := by
  unfold cool
  infer_instance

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
    project v ∈ states ∧ (project v).size = v.plain.size ∧
    ((project v).stop ↔ v.stop)) := by
  decide +kernel

theorem image_ok {v : View} (mem : v ∈ sites) :
    project v ∈ states ∧ (project v).size = v.plain.size ∧
    ((project v).stop ↔ v.stop) :=
  of_decide_eq_true (List.all_eq_true.mp image v mem)

/-- On a high rim, a slot occupied by another large vertex has no
nearby five in its own rotation. -/
abbrev Blank (x : View) :=
  x.b = 7 ∧ 6 ≤ x.c ∧ 6 ≤ x.r ∧ 6 ≤ x.m ∧ 6 ≤ x.l ∧ 6 ≤ x.a

def gap := toward.filter fun x => decide (Blank x)

private theorem free : gap.all fun x => decide (rate x = 0 ∧ x.size = 6 ∧ cool x) := by
  decide +kernel

theorem gap_free {x : View} (h : x ∈ localViews) (b : Blank x) :
    rate x = 0 ∧ x.size = 6 ∧ cool x :=
  of_decide_eq_true (List.all_eq_true.mp free x
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h,beq_iff_eq.mpr b.1⟩,decide_eq_true b⟩))

def coldSites := sites.filter fun x => decide (cool x)

abbrev SimpleStep (x y : View) :=
  x.a = 6 ∧ y.c = 6 ∧ x.l = y.r ∧ ¬ (x.stop ∧ y.stop) ∧ ¬ (x.start ∧ y.start)

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
