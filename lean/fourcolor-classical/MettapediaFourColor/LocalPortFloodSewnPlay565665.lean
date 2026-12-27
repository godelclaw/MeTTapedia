import MettapediaFourColor.LocalPortFloodSewnPlay565565

/-!
# Read the two pairs on opposite sides of the short petals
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

private theorem run565665_1 : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → ink 1 ≠ b → c ≠ d →
    Partition.Options rim565665 ![0, ink 1, ink 2, 0, (ink 1), b, 0, c, d]
      stops565665 stalls565665 := by
  decide +kernel

private theorem run565665_2 : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → ink 2 ≠ b → c ≠ d →
    Partition.Options rim565665 ![0, ink 1, ink 2, 0, (ink 2), b, 0, c, d]
      stops565665 stalls565665 := by
  decide +kernel

private theorem run565665_3 : ∀ b c d : Ink, b ≠ 0 → c ≠ 0 → d ≠ 0 → ink 3 ≠ b → c ≠ d →
    Partition.Options rim565665 ![0, ink 1, ink 2, 0, (ink 3), b, 0, c, d]
      stops565665 stalls565665 := by
  decide +kernel

theorem play565665 : rim565665.Strategy ends565665 := by
  refine start_named (by simp only [ends565665,Set.mem_ofPred_eq]; decide)
    (by simp only [ends565665,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one two
  have mark (j) : w j = 0 ↔ j = 0 ∨ j = 3 ∨ j = 6 := e j
  have shape : w = ![0, ink 1, ink 2, 0, w 4, w 5, 0, w 7, w 8] := by
    funext j
    fin_cases j
    · exact (mark 0).mpr (by decide)
    · exact one
    · exact two
    · exact (mark 3).mpr (by decide)
    · rfl
    · rfl
    · exact (mark 6).mpr (by decide)
    · rfl
    · rfl
  have h4 := mt (mark 4).mp (by decide)
  have h5 := mt (mark 5).mp (by decide)
  have h7 := mt (mark 7).mp (by decide)
  have h8 := mt (mark 8).mp (by decide)
  have a4 : w 4 ≠ w 5 := ok 4
  have a7 : w 7 ≠ w 8 := ok 7
  intro W _ H z dv
  rw [shape]
  have cases : ∀ a : Ink, a ≠ 0 → a = ink 1 ∨ a = ink 2 ∨ a = ink 3 := by decide +kernel
  rcases cases _ h4 with h|h|h <;> rw [h] at a4 ⊢
  · exact Partition.options _ (run565665_1 _ _ _ h5 h7 h8 a4 a7) turns565665 dv
  · exact Partition.options _ (run565665_2 _ _ _ h5 h7 h8 a4 a7) turns565665 dv
  · exact Partition.options _ (run565665_3 _ _ _ h5 h7 h8 a4 a7) turns565665 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
