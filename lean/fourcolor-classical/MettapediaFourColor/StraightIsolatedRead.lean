import MettapediaFourColor.StraightIsolatedDart
import MettapediaFourColor.StraightIsolatedFees

/-!
# Reading both directions at actual low vertices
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

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

def Independent (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ a, 7 ≤ G.degree a → ¬ Touch G a

def unpaid (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℤ :=
  if G.degree a = 5 ∧ Touch G a then 36 else 0

def Distribution (R : Data G) (d : G.Dart) (n : ℕ) :=
  look R d ∈ View.low ∧
  unpaid G d.fst ≤ ∑ i : Index n, View.quote (look R (spoke R d i))

include geo
variable (apart : Independent G)

omit [Fintype W] in
include apart in
theorem rim_apart [Finite W] (d : G.Dart) (h : G.degree d.fst = n + 5) :
    View.Apart (n := n) (rowTier R d) := by
  let _ := Fintype.ofFinite W
  intro i big other
  exact apart _ ((tier_of (geo.minimum_degree _)).2.2.mp big)
    ⟨_,places_adj geo d h i,(tier_of (geo.minimum_degree _)).2.2.mp other⟩

omit [Fintype W] in
theorem distribute [Finite W] (d : G.Dart) (h : G.degree d.fst = n + 5)
    (test : View.atSite (n := n) (rowTier R d) 0 ∈ View.low ∧
     View.demand (n := n) (rowTier R d) ≤ View.outflow (n := n) (rowTier R d)) :
    Distribution R d n := by
  let _ := Fintype.ofFinite W
  have eq : n = 0 ↔ G.degree d.fst = 5 := by omega
  unfold Distribution
  simp only [View.demand,read_tops geo d h,large_iff,eq,View.outflow] at test
  rw [observe_zero geo d h]
  refine ⟨test.1,?_⟩
  simp only [observe geo d h]
  exact test.2

variable (safe : PairChecks R)
include apart safe
omit [Fintype W] in
theorem reading [Finite W] (d : G.Dart) (small : G.degree d.fst ≤ 6) :
    Distribution R d (G.degree d.fst - 5) := by
  have m := geo.minimum_degree d.fst
  rcases (by omega : G.degree d.fst = 5 ∨ G.degree d.fst = 6) with a|a
  · let f (i : Index 0) := station G (places R d i)
    have t := View.five (band (f 0)) (band (f 1)) (band (f 2))
      (band (f 3)) (band (f 4))
    have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4)] =
        rowTier (n := 0) R d := by funext i; fin_cases i <;> rfl
    simp only [read_band,eq] at t
    rw [a]
    exact distribute geo d (n := 0) a (t
      ⟨PairChecks.small_rules geo safe d a small,
        PairChecks.across geo safe d a⟩ (rim_apart geo apart d a))
  let f (i : Index 1) := station G (places R d i)
  have t := View.six (band (f 0)) (band (f 1)) (band (f 2))
    (band (f 3)) (band (f 4)) (band (f 5))
  have eq : ![tier (f 0),tier (f 1),tier (f 2),tier (f 3),tier (f 4),tier (f 5)] =
      rowTier (n := 1) R d := by funext i; fin_cases i <;> rfl
  simp only [read_band,eq] at t
  rw [a]
  exact distribute geo d (n := 1) a (t
    ⟨PairChecks.small_rules geo safe d a small,
      PairChecks.no_bends geo safe d a,PairChecks.opposed geo safe d a⟩
    (rim_apart geo apart d a))

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
