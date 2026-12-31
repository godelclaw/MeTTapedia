import MettapediaFourColor.StraightRebateRates

/-!
# Reading two upper bounds from one incident view
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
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

open View

open Excess (localViews)
set_option maxRecDepth 32768
set_option Elab.async false


def mark (x : View) : ℕ :=
  if x.size = 5 then (if 7 ∈ [x.l,x.a,x.c,x.r] then 5 else 3) else 6

def anyLow (b : ℕ) := if b = 5 then 8 else b

def price (l a b c r : ℕ) := if b = 7 then (0 : ℤ) else cap l a b c r

def valid : Bool :=
  localViews.all fun x =>
    decide (x.b = 7 → ∀ i j : Fin 3,
      let l := i.val+5
      let r := j.val+5
      give x r l ≤ price l x.c (mark x) x.a r ∧
        give x r l ≤ price l x.c (anyLow x.size) x.a r)

set_option maxHeartbeats 2400000 in
-- One marked and one unmarked upper bound for each of the nine pairs of tips.
theorem projected : valid := by decide +kernel

theorem upper_view {x : View} (hx : x ∈ localViews) (hub : x.b = 7)
    {l r : ℕ} (a : Tag l) (b : Tag r) :
    give x r l ≤ price l x.c (mark x) x.a r ∧
    give x r l ≤ price l x.c (anyLow x.size) x.a r := by
  have t := of_decide_eq_true (List.all_eq_true.mp projected x hx) hub
  have u {v : ℕ} (e : Tag v) : ∃ w : Fin 3, w.val + 5 = v := by
    rcases e with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  obtain ⟨i,rfl⟩ := u a
  obtain ⟨j,rfl⟩ := u b
  exact t i j

theorem roof_max (k : ℕ) : roof k ≤ 2040 := by
  unfold roof
  split <;> decide

theorem price_max (l a b c r : ℕ) :
    price l a b c r ≤ if b = 7 then (0 : ℤ) else 2040 := by
  unfold price
  split
  · exact le_rfl
  exact roof_max _

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
