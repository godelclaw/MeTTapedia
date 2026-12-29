import MettapediaFourColor.StraightBranchAxisGap

/-!
# Joint bounds at the two ends of a gap
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Axis
open Port.Height.Flood

private theorem other (n : ℕ) {m : ℕ} (a : m ≠ 7) (b : m ≠ 8) {x y : End} :
    flux n m x y = flux n 9 x y := by simp [flux, send, a, b]

/-- Between two runs, an unmarked pair of ends pays one. -/
theorem sevenRuns (m : ℕ) (u v x y : Bool) :
    let f := flux 7 m ⟨u, true, x⟩ ⟨v, true, y⟩
    (m = 7 → ¬ x ∧ ¬ y) →
    f ≤ 0 ∧ (¬ u → ¬ v → f ≤ -1) := by
  have check : ∀ k : Fin 3, ∀ u v x y : Bool, let m := k.val + 7
    let f := flux 7 m ⟨u, true, x⟩ ⟨v, true, y⟩
    (m = 7 → ¬ x ∧ ¬ y) →
    f ≤ 0 ∧ (¬ u → ¬ v → f ≤ -1) := by decide +kernel
  rcases eq_or_ne m 7 with e | a
  · subst m
    exact check 0 u v x y
  rcases eq_or_ne m 8 with e | b
  · subst m
    exact check 1 u v x y
  rw [other 7 a b]
  simpa only [a, b, Nat.reduceEqDiff, show (2 : Fin 3).val = 2 from rfl,
    Nat.reduceAdd] using check 2 u v x y

/-- A marked singleton pays its own supplement. Only one direction can lose a second unit. -/
theorem sevenEnd (m : ℕ) (u v x y : Bool) :
    let f := flux 7 m ⟨u, true, x⟩ ⟨v, false, y⟩
    (m = 7 → ¬ x ∧ ¬ y) →
    (v → y) →
    f ≤ 0 ∧ (¬ u → f ≤ -1) ∧ (v → f ≤ -1) ∧
      (¬ u → v → (m = 8 → ¬ x) → f ≤ -2) := by
  have check : ∀ k : Fin 3, ∀ u v x y : Bool, let m := k.val + 7
    let f := flux 7 m ⟨u, true, x⟩ ⟨v, false, y⟩
    (m = 7 → ¬ x ∧ ¬ y) →
    (v → y) →
    f ≤ 0 ∧ (¬ u → f ≤ -1) ∧ (v → f ≤ -1) ∧
      (¬ u → v → (m = 8 → ¬ x) → f ≤ -2) := by decide +kernel
  rcases eq_or_ne m 7 with e | a
  · subst m
    exact check 0 u v x y
  rcases eq_or_ne m 8 with e | b
  · subst m
    exact check 1 u v x y
  rw [other 7 a b]
  simpa only [a, b, Nat.reduceEqDiff, show (2 : Fin 3).val = 2 from rfl,
    Nat.reduceAdd] using check 2 u v x y

/-- A gap between singletons. A positive receipt requires two unmarked ends. -/
theorem sevenFree (m : ℕ) (u v x y : Bool) :
    let f := flux 7 m ⟨u, false, x⟩ ⟨v, false, y⟩
    f ≤ 1 ∧ (0 < f → m = 7 ∧ ¬ u ∧ ¬ v ∧ (x ∨ y)) ∧
      (u → -1 < f → m = 7 ∨ (m = 8 ∧ ¬ v ∧ y)) ∧
      (v → -1 < f → m = 7 ∨ (m = 8 ∧ ¬ u ∧ x)) ∧
      (u → v → -2 < f → m = 7 ∨ m = 8) := by
  have check : ∀ k : Fin 3, ∀ u v x y : Bool, let m := k.val + 7
    let f := flux 7 m ⟨u, false, x⟩ ⟨v, false, y⟩
    f ≤ 1 ∧ (0 < f → m = 7 ∧ ¬ u ∧ ¬ v ∧ (x ∨ y)) ∧
      (u → -1 < f → m = 7 ∨ (m = 8 ∧ ¬ v ∧ y)) ∧
      (v → -1 < f → m = 7 ∨ (m = 8 ∧ ¬ u ∧ x)) ∧
      (u → v → -2 < f → m = 7 ∨ m = 8) := by decide +kernel
  rcases eq_or_ne m 7 with e | a
  · subst m
    exact check 0 u v x y
  rcases eq_or_ne m 8 with e | b
  · subst m
    exact check 1 u v x y
  rw [other 7 a b]
  simpa only [a, b, Nat.reduceEqDiff, show (2 : Fin 3).val = 2 from rfl,
    Nat.reduceAdd] using check 2 u v x y

/-- Two runs bring at most one unit to an eight. -/
theorem eightRuns (m : ℕ) (u v x y : Bool) :
    let f := flux 8 m ⟨u, true, x⟩ ⟨v, true, y⟩
    f ≤ 1 ∧ (0 < f → m = 7 ∧ (x ∨ y ∨ (u ∧ v))) := by
  have check : ∀ k : Fin 3, ∀ u v x y : Bool, let m := k.val + 7
    let f := flux 8 m ⟨u, true, x⟩ ⟨v, true, y⟩
    f ≤ 1 ∧ (0 < f → m = 7 ∧ (x ∨ y ∨ (u ∧ v))) := by decide +kernel
  rcases eq_or_ne m 7 with e | a
  · subst m
    exact check 0 u v x y
  rcases eq_or_ne m 8 with e | b
  · subst m
    exact check 1 u v x y
  rw [other 8 a b]
  simpa only [a, b, Nat.reduceEqDiff, show (2 : Fin 3).val = 2 from rfl,
    Nat.reduceAdd] using check 2 u v x y

/-- Only a marked run end and an unmarked pointing singleton can bring two. -/
theorem eightEnd (m : ℕ) (u v x y : Bool) :
    let f := flux 8 m ⟨u, true, x⟩ ⟨v, false, y⟩
    (v → y) →
    f ≤ 2 ∧ (0 < f → m = 7 ∧ (u ∨ x ∨ y) ∧ (v → u)) ∧
      (1 < f → m = 7 ∧ u ∧ ¬ v ∧ y) := by
  have check : ∀ k : Fin 3, ∀ u v x y : Bool, let m := k.val + 7
    let f := flux 8 m ⟨u, true, x⟩ ⟨v, false, y⟩
    (v → y) →
    f ≤ 2 ∧ (0 < f → m = 7 ∧ (u ∨ x ∨ y) ∧ (v → u)) ∧
      (1 < f → m = 7 ∧ u ∧ ¬ v ∧ y) := by decide +kernel
  rcases eq_or_ne m 7 with e | a
  · subst m
    exact check 0 u v x y
  rcases eq_or_ne m 8 with e | b
  · subst m
    exact check 1 u v x y
  rw [other 8 a b]
  simpa only [a, b, Nat.reduceEqDiff, show (2 : Fin 3).val = 2 from rfl,
    Nat.reduceAdd] using check 2 u v x y

/-- No receipt between singletons if either belongs to a pentagonal triangle. -/
theorem eightFree (m : ℕ) (u v x y : Bool) :
    let f := flux 8 m ⟨u, false, x⟩ ⟨v, false, y⟩
    (u → x) →
    (v → y) →
    f ≤ 1 ∧ (0 < f → m = 7 ∧ ¬ u ∧ ¬ v) := by
  have check : ∀ k : Fin 3, ∀ u v x y : Bool, let m := k.val + 7
    let f := flux 8 m ⟨u, false, x⟩ ⟨v, false, y⟩
    (u → x) →
    (v → y) →
    f ≤ 1 ∧ (0 < f → m = 7 ∧ ¬ u ∧ ¬ v) := by decide +kernel
  rcases eq_or_ne m 7 with e | a
  · subst m
    exact check 0 u v x y
  rcases eq_or_ne m 8 with e | b
  · subst m
    exact check 1 u v x y
  rw [other 8 a b]
  simpa only [a, b, Nat.reduceEqDiff, show (2 : Fin 3).val = 2 from rfl,
    Nat.reduceAdd] using check 2 u v x y

/-- A nonagon receives at most one from a gap with one inactive end. -/
theorem nineRuns (m : ℕ) (u v x y : Bool) :
    let f := flux 9 m ⟨u, true, x⟩ ⟨v, true, y⟩
    (m = 7 → ¬ u ∧ ¬ x) →
    f ≤ 1 := by
  have check : ∀ k : Fin 3, ∀ u v x y : Bool, let m := k.val + 7
    let f := flux 9 m ⟨u, true, x⟩ ⟨v, true, y⟩
    (m = 7 → ¬ u ∧ ¬ x) →
    f ≤ 1 := by decide +kernel
  rcases eq_or_ne m 7 with e | a
  · subst m
    exact check 0 u v x y
  rcases eq_or_ne m 8 with e | b
  · subst m
    exact check 1 u v x y
  rw [other 9 a b]
  simpa only [a, b, Nat.reduceEqDiff, show (2 : Fin 3).val = 2 from rfl,
    Nat.reduceAdd] using check 2 u v x y

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
