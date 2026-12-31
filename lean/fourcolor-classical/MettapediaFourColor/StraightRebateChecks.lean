import MettapediaFourColor.StraightRebateRates

/-!
# Charge conservation along low edges and around low vertices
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

def total {n : ℕ} (f : Index n → ℕ) :=
  ∑ i, amount (atSite f i)

set_option maxHeartbeats 1500000 in
-- Compare the five withdrawals after rotation to each site.
theorem pentagon : ∀ a b c d e : Fin 3,
    let f : Index 0 → ℕ := ![a.val+5, b.val+5, c.val+5, d.val+5, e.val+5]
    Five f → 3840 ≤ total f := by decide +kernel

set_option maxHeartbeats 3000000 in
-- Compare the six withdrawals before the opposite pairs are charged.
theorem hexagon : ∀ a b c d e g : Fin 3,
    let f : Index 1 → ℕ := ![a.val+5, b.val+5, c.val+5, d.val+5, e.val+5, g.val+5]
    Six f → 0 ≤ total f := by decide +kernel

abbrev joined (x y : View) :=
  x.size = 5 → y.size = 6 → Join56 x.l x.a x.c x.r y.l y.r

def pairs : Bool :=
  Excess.emitting.all fun x => Excess.emitting.all fun y =>
    decide (compatible x y → joined x y → joined y x →
      give x y.r y.l + give y x.r x.l ≤ 0)

set_option maxHeartbeats 5000000 in
-- Only compatible orientations can represent the same edge.
theorem low_pairs : pairs := by decide +kernel

theorem low_edge {x y : View} (hx : x ∈ localViews) (hy : y ∈ localViews)
    (edge : compatible x y) (l : joined x y) (r : joined y x) :
    give x y.r y.l + give y x.r x.l ≤ 0 := by
  have a (v : View) : v.size ≠ 7 := by unfold View.size; split <;> decide
  have p : x ∈ Excess.emitting := List.mem_filter.mpr ⟨hx,by simpa [edge.1] using a y⟩
  have q : y ∈ Excess.emitting := List.mem_filter.mpr ⟨hy,by simpa [← edge.2.1] using a x⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp low_pairs x p) y q) edge l r

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
