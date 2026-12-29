import MettapediaFourColor.StraightCoinHigh
import MettapediaFourColor.LocalPortTernaryShortPass
import MettapediaFourColor.LocalPortTernaryLongPass
import MettapediaFourColor.LocalPortTernaryPairedShort
import MettapediaFourColor.LocalPortTernaryPairedLong

/-!
# Short rims that would exceed the available charge
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel Parallel Ternary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Pay
open Station
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {n : ℕ} [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}

/-- A bound depending only on the number of large neighbours.
Making it decreasing allows any surviving subset of large vertices. -/
def allowance (k : ℕ) : ℤ :=
  if k < 2 then 43 else if k = 2 then 42 else if k = 3 then 26 else if k = 4 then 12 else 0

theorem allowance_anti : Antitone allowance := by
  intro i j h
  unfold allowance
  split_ifs <;> omega

theorem allowance_max (k : ℕ) : allowance k ≤ 43 :=
  (allowance_anti (Nat.zero_le k)).trans_eq (by decide)

set_option maxRecDepth 32768
set_option Elab.async false

theorem seven_check : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ :=
      ![degreeTag a,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,7]
    36 + allowance (tops g) < coin.atSeven g →
      quadSeven g ∨ lands g ∨
        (g 0 ≠ 7 ∧ (cornerSeven g ∨ twoGaps g ∨ shortPass g)) := by
  decide +kernel

theorem eight_check : ∀ a b c d e f g h : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h]
    115 < coin.onRow w → Marks mirrorEight w ∨ Marks splitEight w ∨
      Marks alternatingEight w ∨ Marks offsetEight w ∨ Marks everyOtherEight w ∨
      Marks distantEight w ∨ Marks pairedShort w ∨ Marks pairedLong w := by
  decide +kernel

theorem marked_check : ∀ a b c d e f g : Bool,
    let w : Index 3 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,7]
    115 < coin.onRow w → tripleEnds w ∨ eightGaps w ∨ longPass w := by
  decide +kernel

theorem nine_check : ∀ a b c d e f g h i : Bool,
    let w : Index 4 → ℕ := ![readFlag a,readFlag b,readFlag c,readFlag d,
      readFlag e,readFlag f,readFlag g,readFlag h,readFlag i]
    151 < coin.onRow w → Marks splitNine w ∨ Marks tripleNine w ∨ Marks everyOtherNine w := by
  decide +kernel

end Pay
end
end FourColor.Augment.Local.Straight.Surround
