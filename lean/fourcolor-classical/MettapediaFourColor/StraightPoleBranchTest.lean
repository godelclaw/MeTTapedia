import MettapediaFourColor.StraightPoleLeastAt

/-!
# Three neighbours in the pentagon graph determine a cyclic pattern
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}

def countFives (f : Index 0 → ℕ) := ∑ i, if f i = 5 then 1 else 0

def branchTag (i : Index 0) : ℕ := if i = 1 ∨ i = 4 then 7 else 5

set_option maxRecDepth 8192 in
theorem branch_test : ∀ a b c d e : Fin 3,
    let g : Index 0 → ℕ := ![a.val + 5, b.val + 5, c.val + 5, d.val + 5, e.val + 5]
    LowRules g → 3 ≤ countFives g →
    countFives g = 3 ∧ ∃ j, ∀ i, g (j + i) = branchTag i := by
  decide +kernel

/-- Two distinct neighbours of a vertex in a five-cycle meet every
other vertex outside this triple. -/
theorem step_five :
    ∀ i j k l : Index 0, j ≠ k → i ≠ l → j ≠ l → k ≠ l →
      (j = i + 1 ∨ i = j + 1) → (k = i + 1 ∨ i = k + 1) →
      (l = j + 1 ∨ j = l + 1) ∨ (l = k + 1 ∨ k = l + 1) := by
  decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
