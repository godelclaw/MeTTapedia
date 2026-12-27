import MettapediaFourColor.LocalPortFloodFlankPlay565666

/-!
# Naming the first edge at the flank of 566566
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



private theorem side566566_1 : ∀ x4 x6 x7 x9 : Ink,
    let u : Word 10 := ![0, ink 1, 0, ink 1, x4, 0, x6, x7, 0, x9]
    (∀ i, u i ≠ u (i+1)) → Choice Partition.Rim566566.shell u flankEnds566566 flankWait566566 := by
  decide +kernel

private theorem side566566_2 : ∀ x4 x6 x7 x9 : Ink,
    let u : Word 10 := ![0, ink 1, 0, ink 2, x4, 0, x6, x7, 0, x9]
    (∀ i, u i ≠ u (i+1)) → Choice Partition.Rim566566.shell u flankEnds566566 flankWait566566 := by
  decide +kernel

private theorem side566566_3 : ∀ x4 x6 x7 x9 : Ink,
    let u : Word 10 := ![0, ink 1, 0, ink 3, x4, 0, x6, x7, 0, x9]
    (∀ i, u i ≠ u (i+1)) → Choice Partition.Rim566566.shell u flankEnds566566 flankWait566566 := by
  decide +kernel

theorem playSide566566 : Accepts Partition.Rim566566.shell side566566 := by
  refine name_edge (by simp only [side566566,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one
  have shape : w = ![0, ink 1, 0, w 3, w 4, 0, w 6, w 7, 0, w 9] := by
    funext j
    fin_cases j
    · exact e 0 (by simp only [side566566,Set.mem_ofPred_eq]; decide)
    · exact one
    · exact e 2 (by simp only [side566566,Set.mem_ofPred_eq]; decide)
    · rfl
    · rfl
    · exact e 5 (by simp only [side566566,Set.mem_ofPred_eq]; decide)
    · rfl
    · rfl
    · exact e 8 (by simp only [side566566,Set.mem_ofPred_eq]; decide)
    · rfl
  have h : w 3 ≠ 0 := by
    rw [← e 2 (by simp only [side566566,Set.mem_ofPred_eq]; decide)]
    exact (show w 2 ≠ w 3 from ok 2).symm
  have cases : ∀ a : Ink, a ≠ 0 → a = ink 1 ∨ a = ink 2 ∨ a = ink 3 := by decide +kernel
  rw [shape] at ok ⊢
  intro W _ H z dv
  rcases cases _ h with r|r|r <;> rw [r] at ok ⊢
  · exact Choice.apply (side566566_1 (w 4) (w 6) (w 7) (w 9) ok)
      flankTurns566566 dv
  · exact Choice.apply (side566566_2 (w 4) (w 6) (w 7) (w 9) ok)
      flankTurns566566 dv
  · exact Choice.apply (side566566_3 (w 4) (w 6) (w 7) (w 9) ok)
      flankTurns566566 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
