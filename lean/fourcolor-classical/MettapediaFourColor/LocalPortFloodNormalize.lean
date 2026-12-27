import MettapediaFourColor.LocalPortFloodFourShort

/-!
# Normalizing the common seam colour and the first two free positions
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
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
def triPick : Set (Index 0) := {i | i = 0 ∨ i = 2 ∨ i = 3}

theorem tri_marks (i : Fin 8) : arcEight.Mark triPick i ↔ i ∈ third 8 := by
  revert i
  unfold Layout.Mark
  simp only [triPick,third,Set.mem_ofPred_eq]
  decide +kernel

theorem tri_strategy : arcEight.Strategy (third 8) := by
  apply read_marks _ _ tri_marks
  apply arcEight.normalized triPick
  · rw [tri_marks]; unfold third; simp
  · rw [tri_marks]; unfold third; simp
  intro w ok e one two
  have mark (i) : w i = 0 ↔ i = 0 ∨ i = 3 ∨ i = 5 := (e i).trans (tri_marks i)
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
    rfl
  have check : ∀ a b c : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 → b ≠ c →
      Partition.Options arcEight ![0, ink 1, ink 2, 0, a, 0, b, c]
        [023121, 023123, 023131, 023213, 023231]
        [01201013, 01201021, 01201023, 01201031, 01202021,
         01202023, 01202032, 01203021, 01203023] := by
    decide +kernel
  rw [shape]
  refine @Partition.options _ _ _ arcEight _ _ _ (check (w 4) (w 6) (w 7)
    (mt (mark 4).mp (by decide)) (mt (mark 6).mp (by decide))
    (mt (mark 7).mp (by decide)) (ok 6)) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact way01201013
  · exact way01201021
  · exact way01201023
  · exact way01201031
  · exact way01202021
  · exact way01202023
  · exact way01202032
  · exact way01203021
  · exact way01203023

theorem four_marks (i : Fin 6) : arcSix.Mark (tips 5) i ↔ i ∈ tips 6 := by
  revert i
  unfold Layout.Mark
  simp only [tips,Set.mem_ofPred_eq]
  decide +kernel

theorem four_strategy : arcSix.Strategy (tips 6) := by
  apply read_marks _ _ four_marks
  apply arcSix.normalized (tips 5)
  · rw [four_marks]; unfold tips; simp
  · rw [four_marks]; unfold tips; simp
  intro w ok e one two
  have mark (i) : w i = 0 ↔ i = 0 ∨ i = 3 := (e i).trans (four_marks i)
  have shape : w = ![0, ink 1, ink 2, 0, w 4, w 5] := by
    funext j
    fin_cases j
    · exact (mark 0).mpr (by decide)
    · exact one
    · exact two
    · exact (mark 3).mpr (by decide)
    · rfl
    rfl
  have check : ∀ b c : Ink, b ≠ 0 → c ≠ 0 → b ≠ c →
      Partition.Options arcSix ![0, ink 1, ink 2, 0, b, c]
        [023121, 023123, 023131] [012013, 012021, 012031] := by
    decide +kernel
  rw [shape]
  refine @Partition.options _ _ _ arcSix _ _ _ (check (w 4) (w 5)
    (mt (mark 4).mp (by decide)) (mt (mark 5).mp (by decide)) (ok 4)) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact way012013
  · exact way012021
  · exact way012031

end Flood

end
end FourColor.Augment.Local.Port.Height
