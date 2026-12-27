import MettapediaFourColor.LocalPortFloodThirdTurns

/-!
# Closed plays at the third position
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


theorem play566555 : rim566555.Strategy ends566555 := by
  refine start_named (by simp only [ends566555,Set.mem_ofPred_eq]; decide)
    (by simp only [ends566555,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one two
  have mark (j) : w j = 0 ↔ j = 0 ∨ j = 3 ∨ j = 5 := e j
  have shape : w = ![0, ink 1, ink 2, 0, w 4, 0, w 6, w 7] := by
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
  have h4 := mt (mark 4).mp (by decide)
  have h6 := mt (mark 6).mp (by decide)
  have h7 := mt (mark 7).mp (by decide)
  have a6 : w 6 ≠ w 7 := ok 6
  intro W _ H z dv
  rw [shape]
  have check : ∀ a b c : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 → b ≠ c →
    Partition.Options rim566555 ![0, ink 1, ink 2, 0, a, 0, b, c]
      stops566555 stalls566555 := by decide +kernel
  exact Partition.options _
    (check _ _ _ h4 h6 h7 a6) turns566555 dv

theorem play566655 : rim566655.Strategy ends566655 := by
  refine start_named (by simp only [ends566655,Set.mem_ofPred_eq]; decide)
    (by simp only [ends566655,Set.mem_ofPred_eq]; decide) ?_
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
    Partition.Options rim566655 ![0, ink 1, ink 2, 0, a, 0, b, 0, c]
      stops566655 stalls566655 := by decide +kernel
  exact Partition.options _
    (check _ _ _ h4 h6 h8) turns566655 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
