import MettapediaFourColor.StraightRidgeCheck

/-!
# The two price comparisons agree at an isolated high vertex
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

namespace Ridge
open View

set_option maxRecDepth 32768
set_option Elab.async false

private theorem turns : sites.all fun u => decide (
    (u.plain.c ≠ 7 → u.plain.digits ≠ 776556) ∧
    (u.plain.a ≠ 7 → u.plain.digits ≠ 765567) ∧
    rate u.plain = quote (project u).plain ∧
    project u.plain = (project u).plain ∧
    ((project u).plain.c = 5 ∨ (project u).plain.c = 6) ∧
    ((project u).plain.a = 5 ∨ (project u).plain.a = 6) ∧
    tilt (project u).plain 5 = 0 ∧ tilt (project u).plain 6 = 0 ∧
    tilt (project u).plain.prev 5 = 0 ∧ tilt (project u).plain.prev 6 = 0) := by
  decide +kernel

theorem plain_bill {u v : View} (hu : u ∈ sites) (hv : v ∈ sites)
    (a : u.plain.c ≠ 7) (b : v.plain.a ≠ 7) :
    View.bill (project u) (project v) =
      rate u.plain + fee u.plain v.plain + 12 * (if (project u).stop then 1 else 0) := by
  obtain ⟨l,_,pay,x,c,_,_,_,p,q⟩ := of_decide_eq_true (List.all_eq_true.mp turns u hu)
  obtain ⟨_,r,_,y,_,d,s,t,_,_⟩ := of_decide_eq_true (List.all_eq_true.mp turns v hv)
  have no : extra u.plain v.plain = 0 := by simp [extra,l a,r b]
  have zero : tilt (project v).plain (project u).plain.c = 0 := by
    rcases c with g|g <;> rw [g] <;> assumption
  have none' : tilt (project u).plain.prev (project v).plain.a = 0 := by
    rcases d with g|g <;> rw [g] <;> assumption
  rw [View.bill,receive,zero,none',pay,fee,x,y,no]
  split <;> simp

private theorem stopping : sites.all fun u => decide (
    (Blank u.plain → ¬(project u).stop) ∧
    (cool u.plain → cool u) ∧ ((project u).start ↔ u.start)) := by
  decide +kernel

theorem blank_stop {u : View} (mem : u ∈ sites) (h : Blank u.plain) :
    ¬ (project u).stop := (of_decide_eq_true (List.all_eq_true.mp stopping u mem)).1 h

theorem cold {u : View} (mem : u ∈ sites) (h : cool u.plain) :
    some u ∈ slots := List.mem_cons.mpr (Or.inr (List.mem_map.mpr
      ⟨u,List.mem_filter.mpr ⟨mem,decide_eq_true
        ((of_decide_eq_true (List.all_eq_true.mp stopping u mem)).2.1 h)⟩,rfl⟩))

theorem shared {u v : View} (hu : u ∈ sites) (hv : v ∈ sites)
    (a : u.plain.a = 6) (b : v.plain.c = 6) (t : View.Link (project u) (project v)) :
    legal (some u) (some v) := by
  have ok := t.2.2.2
  rw [(image_ok hu).2.2,(image_ok hv).2.2,
    (of_decide_eq_true (List.all_eq_true.mp stopping u hu)).2.2,
    (of_decide_eq_true (List.all_eq_true.mp stopping v hv)).2.2] at ok
  exact decide_eq_true (show SimpleStep u v from ⟨a,b,t.2.2.1,ok⟩)

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
