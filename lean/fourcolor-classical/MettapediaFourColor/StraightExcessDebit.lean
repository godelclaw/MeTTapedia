import MettapediaFourColor.StraightExcessLink
import MettapediaFourColor.StraightIsolatedDebit

/-!
# Count each shared pentagon and each directed price on the actual rim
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
open View Incidence

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)

variable (u : Index n → View)
    (ok : ∀ i, Reading R d u i)
local notation "a" => (erase d R u)

include geo num high ok

omit [Fintype W] in
theorem actual [Finite W] (i : Index n) :
    entry R (k i) + 12 * (if (project (u i)).stop then (1:ℤ) else 0) =
    weight (a i) (a (i+1)) := by
  rw [entry_at geo d num high,erase,erase]
  by_cases sm : G.degree (z i) ≤ 6
  · simp only [sm,↓reduceIte,(image_ok (ok i).mem).2.2.1]
    by_cases b : G.degree (z (i+1)) ≤ 6 <;>
      simp only [b,↓reduceIte,weight,(ok i).low sm] <;>
      first | rw [(ok _).low b]; split <;> simp | split <;> simp
  rw [ite_eq_right sm,ite_eq_right sm,(ok i).high (Nat.lt_of_not_ge sm)]
  rw [weight,ite_eq_right (by decide : ¬(project blank).stop)]
  simp

theorem estimate (h : StripRules R) :
    net R d.fst + 12 * arrivals G d.fst ≤ ∑ i, weight (a i) (a (i+1)) := by
  have count := count_marks geo h d num high _ (fun i => project (u i))
    (fun i => (ok i).name) (marking d u ok)
  simp only [← actual geo d num high u ok, Finset.sum_add_distrib,← Finset.mul_sum,
    net,scan geo (entry R) d num]
  exact add_le_add (le_refl _) (by gcongr)

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
