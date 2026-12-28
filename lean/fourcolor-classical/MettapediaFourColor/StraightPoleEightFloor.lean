import MettapediaFourColor.StraightPoleSevenFloor

/-!
# Binary rims of length eight within the available margin
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}

abbrev Marks {k : ℕ} [NeZero k] (L : Layout n k) (f : Index n → ℕ) :=
  ∃ i, ∀ j, L.width j = 1 → f (i+j) = 5

abbrev TightPair (f : Index n → ℕ) :=
  floorSum f = 36 ∧ ∃ i, f i = 5 ∧ f (i+1) = 6 ∧ f (i+1+1) = 6 ∧ f (i+1+1+1) = 5

abbrev TightTriple (f : Index n → ℕ) :=
  35 ≤ floorSum f ∧ ∃ i, f i = 6 ∧ f (i+1) = 5 ∧ f (i+1+1) = 5 ∧
    f (i+1+1+1) = 5 ∧ f (i+1+1+1+1) = 6

def readFlag (b : Bool) : ℕ := if b then 5 else 6

theorem read_row {f : Index n → ℕ} (low : ∀ i, f i = 5 ∨ f i = 6) :
    ∃ c : Index n → Bool, ∀ i, readFlag (c i) = f i := by
  refine ⟨fun i => decide (f i = 5),fun i => ?_⟩
  rcases low i with h|h <;> simp [readFlag,h]

set_option maxRecDepth 8192 in
theorem eight_check : ∀ a b c d e f g h : Bool,
    let f : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h]
    floorSum f ≤ 36 → Marks mirrorEight f ∨ Marks splitEight f ∨ TightPair f := by
  decide +kernel

theorem eight_floor (f : Index 3 → ℕ) (low : ∀ i, f i = 5 ∨ f i = 6)
    (cheap : floorSum f ≤ 36) :
    Marks mirrorEight f ∨ Marks splitEight f ∨ TightPair f := by
  obtain ⟨c,read⟩ := read_row low
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7)] = f := by
    simp only [read]
    funext i
    fin_cases i <;> rfl
  have test := eight_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  dsimp only at test
  rw [shape] at test
  exact test cheap

end
end FourColor.Augment.Local.Straight.Surround
