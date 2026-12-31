import MettapediaFourColor.StraightIsolatedRead
import MettapediaFourColor.StraightRidgeCosts

/-!
# A high pair fixes the centre and flanks of every incident short rotation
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
def Distribution (R : Data G) (d : G.Dart) (n : ℕ) :=
  look R d ∈ localViews ∧
  unpaid G d.fst ≤ ∑ i : Index n, rate (look R (spoke R d i))

include geo

variable (quiet : Quiet G)

omit [Fintype W] in
include quiet in
theorem flanks [Finite W] (d : G.Dart) (h : G.degree d.fst = n + 5) :
    Flanks (n := n) (rowTier R d) := by
  let _ := Fintype.ofFinite W
  let z : Index n → W := places R d
  intro i big other
  have a : 7 ≤ G.degree (z i) := (tier_of (geo.minimum_degree _)).2.2.mp big
  have b : 7 ≤ G.degree (z (i+1)) := (tier_of (geo.minimum_degree _)).2.2.mp other
  have e := places_adj geo d h i
  have l := quiet _ a _ e b
  have r := quiet _ b _ e.symm a
  refine ⟨?_,fun t => l _ ?_ ((tier_of (geo.minimum_degree _)).1.mp t),
    fun t => r _ (places_adj geo d h (i+1)) ((tier_of (geo.minimum_degree _)).1.mp t)⟩
  · have e' := (spoke R d i).adj.symm
    rw [spoke_centre] at e'
    have := l d.fst e'
    omega
  · simpa only [sub_add_cancel] using (places_adj geo d h (i-1)).symm

omit [Fintype W] in
theorem distribute [Finite W] (d : G.Dart) (h : G.degree d.fst = n + 5)
    (test : View.atSite (n := n) (rowTier R d) 0 ∈ localViews ∧
     View.demand (n := n) (rowTier R d) ≤ total (n := n) (rowTier R d)) :
    Distribution R d n := by
  let _ := Fintype.ofFinite W
  have eq : n = 0 ↔ G.degree d.fst = 5 := by omega
  unfold Distribution
  simp only [View.demand,read_tops geo d h,large_iff,eq,total] at test
  rw [observe_zero geo d h]
  refine ⟨test.1,?_⟩
  simp only [observe geo d h]
  exact test.2

variable (safe : PairChecks R)
include quiet safe
omit [Fintype W] in
theorem reading [Finite W] (d : G.Dart) (small : G.degree d.fst ≤ 6) :
    Distribution R d (G.degree d.fst - 5) := by
  have m := geo.minimum_degree d.fst
  rcases (by omega : G.degree d.fst = 5 ∨ G.degree d.fst = 6) with a|a
  · let f (i : Index 0) := station G (places R d i)
    have t := at_five (band (f 0)) (band (f 1)) (band (f 2))
      (band (f 3)) (band (f 4))
    have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4)] =
        rowTier (n := 0) R d := by funext i; fin_cases i <;> rfl
    simp only [read_band,eq] at t
    rw [a]
    exact distribute geo d (n := 0) a (t
      ⟨PairChecks.small_rules geo safe d a small,
        PairChecks.across geo safe d a⟩ (flanks geo quiet d a))
  let f (i : Index 1) := station G (places R d i)
  have t := at_six (band (f 0)) (band (f 1)) (band (f 2))
    (band (f 3)) (band (f 4)) (band (f 5))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4),tier (f 5)] =
      rowTier (n := 1) R d := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at t
  rw [a]
  exact distribute geo d (n := 1) a (t
    ⟨PairChecks.small_rules geo safe d a small,
      PairChecks.no_bends geo safe d a,PairChecks.opposed geo safe d a⟩
    (flanks geo quiet d a))

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
