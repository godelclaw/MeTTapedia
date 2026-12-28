import MettapediaFourColor.StraightPoleEightFloor

/-!
# Binary rims of length ten within the available margin
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

set_option maxRecDepth 8192 in
theorem ten_check : ∀ a b c d e f g h i j : Bool,
    let f : Index 5 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h,
      readFlag i,readFlag j]
    floorSum f ≤ 36 → TightPair f ∨ TightTriple f := by
  decide +kernel

theorem ten_floor (f : Index 5 → ℕ) (low : ∀ i, f i = 5 ∨ f i = 6)
    (cheap : floorSum f ≤ 36) :
    TightPair f ∨ TightTriple f := by
  obtain ⟨c,read⟩ := read_row low
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7),
      readFlag (c 8),readFlag (c 9)] = f := by
    simp only [read]
    funext i
    fin_cases i <;> rfl
  have test := ten_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  dsimp only at test
  rw [shape] at test
  exact test cheap

end
end FourColor.Augment.Local.Straight.Surround
