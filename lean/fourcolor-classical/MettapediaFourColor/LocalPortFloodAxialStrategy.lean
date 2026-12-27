import MettapediaFourColor.LocalPortFloodAxialLong

/-!
# Entry into the two axial plays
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


theorem axialPlay565656 : rim565656.Strategy along565656 := by
  refine start_named (by simp only [along565656,Set.mem_ofPred_eq]; decide)
    (by simp only [along565656,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one two
  have mark (j) : w j = 0 ↔ j = 0 ∨ j = 3 ∨ j = 5 ∨ j = 7 := e j
  have shape : w = ![0, ink 1, ink 2, 0, w 4, 0, w 6, 0, w 8] := by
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
  have h4 := mt (mark 4).mp (by decide)
  have h6 := mt (mark 6).mp (by decide)
  have h8 := mt (mark 8).mp (by decide)
  intro W _ H z dv
  rw [shape]
  have check : ∀ a b c : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    Partition.Options rim565656 ![0, ink 1, ink 2, 0, a, 0, b, 0, c]
      axialEnds565656 axialWait565656 := by decide +kernel
  exact Partition.options _
    (check _ _ _ h4 h6 h8) axisTurns565656 dv
private theorem axialCase1 :
    ∀ a c d : Ink, a ≠ 0 → c ≠ 0 → d ≠ 0 → ink 1 ≠ c →
      Partition.Options rim565666 ![0, ink 1, ink 2, 0, a, 0, ink 1, c, 0, d]
        axialEnds565666 axialWait565666 := by
  decide +kernel

private theorem axialCase2 :
    ∀ a c d : Ink, a ≠ 0 → c ≠ 0 → d ≠ 0 → ink 2 ≠ c →
      Partition.Options rim565666 ![0, ink 1, ink 2, 0, a, 0, ink 2, c, 0, d]
        axialEnds565666 axialWait565666 := by
  decide +kernel

private theorem axialCase3 :
    ∀ a c d : Ink, a ≠ 0 → c ≠ 0 → d ≠ 0 → ink 3 ≠ c →
      Partition.Options rim565666 ![0, ink 1, ink 2, 0, a, 0, ink 3, c, 0, d]
        axialEnds565666 axialWait565666 := by
  decide +kernel

theorem axialPlay565666 : rim565666.Strategy along565666 := by
  refine start_named (by simp only [along565666,Set.mem_ofPred_eq]; decide)
    (by simp only [along565666,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one two
  have mark (j) : w j = 0 ↔ j = 0 ∨ j = 3 ∨ j = 5 ∨ j = 8 := e j
  have shape : w = ![0, ink 1, ink 2, 0, w 4, 0, w 6, w 7, 0, w 9] := by
    funext j
    fin_cases j
    · exact (mark 0).mpr (by decide)
    · exact one
    · exact two
    · exact (mark 3).mpr (by decide)
    · rfl
    · exact (mark 5).mpr (by decide)
    · rfl
    · rfl
    · exact (mark 8).mpr (by decide)
    · rfl
  have h4 := mt (mark 4).mp (by decide)
  have h6 := mt (mark 6).mp (by decide)
  have h7 := mt (mark 7).mp (by decide)
  have h9 := mt (mark 9).mp (by decide)
  have a6 : w 6 ≠ w 7 := ok 6
  intro W _ H z dv
  rw [shape]
  have cases : ∀ a : Ink, a ≠ 0 → a = ink 1 ∨ a = ink 2 ∨ a = ink 3 := by decide +kernel
  rcases cases _ h6 with h|h|h <;> rw [h] at a6 ⊢
  · exact Partition.options _ (axialCase1 _ _ _ h4 h7 h9 a6) axisTurns565666 dv
  · exact Partition.options _ (axialCase2 _ _ _ h4 h7 h9 a6) axisTurns565666 dv
  · exact Partition.options _ (axialCase3 _ _ _ h4 h7 h9 a6) axisTurns565666 dv

theorem axialPlay566656 : rim566656.Strategy along566656 := by
  refine Mirror.strategy ?_ ?_ axialPlay565666
  · unfold Mirror Layout.Joined
    decide +kernel
  simp only [along566656,along565666,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
