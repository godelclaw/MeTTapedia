import MettapediaFourColor.StraightAngleLink

/-!
# Executable tests for the two inputs to the neighbourhood calculation
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


def wordTest : {n : ℕ} → (f : Index n → ℕ) → Decidable (Allowed f)
  | 0, f => by rw [Allowed]; infer_instance
  | 1, f => by rw [Allowed]; infer_instance
  | 2, f => by rw [Allowed]; infer_instance
  | m+3, f => by rw [Allowed]; infer_instance

abbrev Directed (x y : Word) : Prop :=
  x.2 0 = min y.1 7 ∧ x.2 1 = y.2 (-1) ∧
  (x.1 ≤ 6 → y.1 ≤ 6 → quoteAt x y + quoteAt y x = 0) ∧
  (x.1 = 5 → y.1 = 6 → 7 ∉ sidesOf x → y.2 (-2) ≠ 5 ∧ y.2 2 ≠ 5) ∧
  (x.1 = 7 → y.1 = 5 → forced (rowOf x) 0 → 7 ∈ sidesOf y) ∧
  (x.1 = 7 → y.1 ≤ 6 → sevenCost (rowOf x) = 80 →
    quoteAt y x = unitAt (rowOf x) (0 : Index 2) (forced (rowOf x) 0)) ∧
  (8 ≤ x.1 → y.1 ≤ 6 →
    quoteAt y x = unitAt (rowOf x) (0 : Index (x.1 - 5)) false)

def endTest (x y : Word) : Bool := decide (Directed x y)

/-- No unbounded search over the degree is needed at an edge whose
endpoints are already known to be legal words. -/
theorem endTest_iff {x y : Word} (ok : WellFormed x) :
    endTest x y ↔ Check x y := by
  rw [endTest,decide_eq_true_eq]
  unfold Directed Check
  rw [and_iff_right ok]
  have e : x.1 = x.1 - 5 + 5 := by
    obtain ⟨k,a,_⟩ := ok
    omega
  have eq (k : ℕ) (h : x.1 = k + 5) : k = x.1 - 5 := by omega
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun p k h => eq k h ▸ p,fun p => p _ e⟩

def keeps {n : ℕ} (f : Index n → ℕ) : Bool := @decide (Allowed f) (wordTest f)

theorem keeps_iff {n : ℕ} (f : Index n → ℕ) : keeps f ↔ Allowed f :=
  @decide_eq_true_eq _ (wordTest f) |> Iff.of_eq

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
