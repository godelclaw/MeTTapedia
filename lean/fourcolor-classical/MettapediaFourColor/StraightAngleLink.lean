import MettapediaFourColor.StraightAngleWord

/-!
# Tests at a single end of an edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


def quoteAt (x y : Word) : ℤ :=
  send (min x.1 7) (x.2 (-2)) (x.2 (-1)) (x.2 0) (x.2 1) (x.2 2) (y.2 2) (y.2 (-2))

def sidesOf (x : Word) := [x.2 (-2), x.2 (-1), x.2 1, x.2 2]

def Check (x y : Word) :=
  WellFormed x ∧ x.2 0 = min y.1 7 ∧ x.2 1 = y.2 (-1) ∧
  (x.1 ≤ 6 → y.1 ≤ 6 → quoteAt x y + quoteAt y x = 0) ∧
  (x.1 = 5 → y.1 = 6 → 7 ∉ sidesOf x → y.2 (-2) ≠ 5 ∧ y.2 2 ≠ 5) ∧
  (x.1 = 7 → y.1 = 5 → forced (rowOf x) 0 → 7 ∈ sidesOf y) ∧
  (x.1 = 7 → y.1 ≤ 6 → sevenCost (rowOf x) = 80 →
    quoteAt y x = unitAt (rowOf x) (0 : Index 2) (forced (rowOf x) 0)) ∧
  (∀ k : ℕ, x.1 = k + 5 → 8 ≤ x.1 → y.1 ≤ 6 →
    quoteAt y x = unitAt (rowOf x) (0 : Index k) false)

def Compatible (x y : Word) := Check x y ∧ Check y x

theorem sides_raw (R : Data G) (d : G.Dart) :
    sidesOf (raw R d) = [farL R d,nearL R d,nearR R d,farR R d] := by
  simp only [sidesOf,raw,zpow_neg,zpow_one,zpow_two,Equiv.Perm.inv_def,
    Equiv.Perm.mul_apply,Equiv.symm_symm]
  rfl

include geo
theorem chop (v : W) : min (G.degree v) 7 = tier (station G v) := by
  have a := geo.minimum_degree v
  obtain ⟨f,s,h⟩ := tier_of a
  omega

theorem quote_raw (d : G.Dart) :
    quoteAt (raw R d) (raw R d.symm) = ask R d := by
  simp only [quoteAt,raw,chop geo,zpow_neg,zpow_one,zpow_two,zpow_zero,
    Equiv.Perm.one_apply,Equiv.Perm.inv_def,Equiv.Perm.mul_apply,Equiv.symm_symm]
  rfl

theorem cite (d : G.Dart) (hi : 7 ≤ G.degree d.fst) (lo : G.degree d.symm.fst ≤ 6) :
    quoteAt (raw R d.symm) (raw R d) = entry R d := by
  rw [entry,ite_eq_right (by omega : ¬ G.degree d.fst ≤ 6),
    ite_eq_left (show G.degree d.snd ≤ 6 from lo)]
  simpa only [Dart.symm_symm] using quote_raw geo d.symm

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
