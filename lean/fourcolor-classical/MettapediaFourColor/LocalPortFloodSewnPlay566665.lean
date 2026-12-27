import MettapediaFourColor.LocalPortFloodSewnPlay565665

/-!
# Read the ten positions from either side of the common seam
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


private theorem fixed (u : Ink) (no : u ≠ 0) : u = ink 1 ∨ u = ink 2 ∨ u = ink 3 := by
  revert u
  decide +kernel

private theorem run566665_1 : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → c ≠ d →
    EitherName rim566665 ![0, ink 1, ink 2, 0, (ink 1), 0, b, 0, c, d]
      stops566665 stalls566665 := by
  decide +kernel

private theorem run566665_2 : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → c ≠ d →
    EitherName rim566665 ![0, ink 1, ink 2, 0, (ink 2), 0, b, 0, c, d]
      stops566665 stalls566665 := by
  decide +kernel

private theorem run566665_3 : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → c ≠ d →
    EitherName rim566665 ![0, ink 1, ink 2, 0, (ink 3), 0, b, 0, c, d]
      stops566665 stalls566665 := by
  decide +kernel

theorem play566665 : rim566665.Strategy ends566665 := by
  refine start_named (by simp only [ends566665,Set.mem_ofPred_eq]; decide)
    (by simp only [ends566665,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one two
  have mark (j) : w j = 0 ↔ j = 0 ∨ j = 3 ∨ j = 5 ∨ j = 7 := e j
  have shape : w = ![0, ink 1, ink 2, 0, w 4, 0, w 6, 0, w 8, w 9] := by
    funext j
    fin_cases j
    · exact (mark 0).mpr (by decide)
    · exact one
    · exact two
    · exact (mark 3).mpr (by decide)
    · rfl
    · exact (mark 5).mpr (by decide)
    · rfl
    · exact (mark 7).mpr (by decide)
    · rfl
    · rfl
  have h4 := mt (mark 4).mp (by decide)
  have h6 := mt (mark 6).mp (by decide)
  have h8 := mt (mark 8).mp (by decide)
  have h9 := mt (mark 9).mp (by decide)
  have a8 : w 8 ≠ w 9 := ok 8
  have sym : SeamFlip rim566665 rim566665 := by unfold SeamFlip Layout.Joined; decide +kernel
  intro W _ H z dv
  rw [shape]
  rcases fixed _ h4 with h|h|h <;> rw [h]
  · exact sym.names (run566665_1 _ _ _ h6 h8 h9 a8) turns566665 dv
  · exact sym.names (run566665_2 _ _ _ h6 h8 h9 a8) turns566665 dv
  · exact sym.names (run566665_3 _ _ _ h6 h8 h9 a8) turns566665 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
