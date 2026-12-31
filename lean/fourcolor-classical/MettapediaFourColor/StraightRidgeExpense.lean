import MettapediaFourColor.StraightRidgeCold
import MettapediaFourColor.StraightRidgeCircuit
import MettapediaFourColor.StraightIsolatedLocal

/-!
# One accounting identity for isolated and incident high vertices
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

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)
local notation "k" => (spoke R d : Index n → G.Dart)


variable (u : Index n → View)
    (mem : ∀ i, u i ∈ sites)
    (read : ∀ i, (u i).plain = rim R d i)
    (ok : ∀ i, Named G (places R d i) (places R d (i - 1)) (places R d (i + 1))
      (project (rim R d i)) (project (u i)))

open Incidence

def price (R : Data G) (d : G.Dart) (u : Index n → View) (i : Index n) :=
  entry R (spoke R d i) + 12 * (if (project (u i)).stop then (1:ℤ) else 0)

include geo num high mem read

include ok in
theorem assessment (h : StripRules R) :
    net R d.fst + 12 * arrivals G d.fst ≤ ∑ i, price R d u i := by
  have count := arrival_stops geo h d num high _ (fun i => project (u i)) ok
    (chain geo d num high u mem read ok h)
  simp only [price,Finset.sum_add_distrib,← Finset.mul_sum,net,scan geo (entry R) d num]
  exact add_le_add (le_refl _) (by gcongr)

omit [Fintype W] in
theorem at_gap [Finite W] (quiet : Quiet G) (i : Index n) :
    price R d u i = weight (erase d R u i) (erase d R u (i+1)) := by
  rw [price,entry_at geo d num high,erase,erase]
  by_cases a : G.degree (z i) ≤ 6
  · simp only [a,↓reduceIte,(image_ok (mem i)).2.2]
    by_cases b : G.degree (z (i+1)) ≤ 6 <;>
      simp only [b,↓reduceIte,weight,read] <;> split <;> simp
  · rw [ite_eq_right a,ite_eq_right a]
    have big : 7 ≤ G.degree (k i).fst := by rw [spoke_centre]; exact high
    have t : Blank (u i).plain := by
      rw [read]
      exact (blank geo quiet (k i).symm big (Nat.lt_of_not_ge a)).1
    simp [weight,blank_stop (mem i) t]

omit [Fintype W] in
theorem regular [Finite W] (alone : ¬Touch G d.fst) (i : Index n) :
    price R d u i = View.bill (project (u i)) (project (u (i+1))) := by
  have sm (j : Index n) : G.degree (z j) ≤ 6 := by
    have e := (k j).adj
    rw [spoke_centre] at e
    exact le_of_not_gt fun t => alone ⟨_,e,t⟩
  have no (j : Index n) : code (k j) ≠ 7 :=
    fun ht => (sm j).not_gt ((tier_of (geo.minimum_degree _)).2.2.mp ht)
  have c := (nearby geo d num (i-1)).2.1
  rw [sub_add_cancel] at c
  have a := (nearby geo d num (i+1)).1
  rw [price,entry_at geo d num high,ite_eq_left (sm i),ite_eq_left (sm (i+1)),
    plain_bill (mem i) (mem (i+1)) (by rw [read,c]; exact no _)
      (by rw [read,a]; exact no _),read,read]

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
