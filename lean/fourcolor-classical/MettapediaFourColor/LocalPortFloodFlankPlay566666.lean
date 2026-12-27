import MettapediaFourColor.LocalPortFloodFlankPlay566566

/-!
# Naming the first edge at the flank of 566666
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



private theorem side566666_1 : ∀ x4 x6 x8 x10 : Ink,
    let u : Word 11 := ![0, ink 1, 0, ink 1, x4, 0, x6, 0, x8, 0, x10]
    (∀ i, u i ≠ u (i+1)) → Choice hex u flankEnds566666 flankWait566666 := by
  decide +kernel

private theorem side566666_2 : ∀ x4 x6 x8 x10 : Ink,
    let u : Word 11 := ![0, ink 1, 0, ink 2, x4, 0, x6, 0, x8, 0, x10]
    (∀ i, u i ≠ u (i+1)) → Choice hex u flankEnds566666 flankWait566666 := by
  decide +kernel

private theorem side566666_3 : ∀ x4 x6 x8 x10 : Ink,
    let u : Word 11 := ![0, ink 1, 0, ink 3, x4, 0, x6, 0, x8, 0, x10]
    (∀ i, u i ≠ u (i+1)) → Choice hex u flankEnds566666 flankWait566666 := by
  decide +kernel

theorem playSide566666 : Accepts hex side566666 := by
  refine name_edge (by simp only [side566666,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one
  have shape : w = ![0, ink 1, 0, w 3, w 4, 0, w 6, 0, w 8, 0, w 10] := by
    funext j
    fin_cases j
    · exact e 0 (by simp only [side566666,Set.mem_ofPred_eq]; decide)
    · exact one
    · exact e 2 (by simp only [side566666,Set.mem_ofPred_eq]; decide)
    · rfl
    · rfl
    · exact e 5 (by simp only [side566666,Set.mem_ofPred_eq]; decide)
    · rfl
    · exact e 7 (by simp only [side566666,Set.mem_ofPred_eq]; decide)
    · rfl
    · exact e 9 (by simp only [side566666,Set.mem_ofPred_eq]; decide)
    · rfl
  have h : w 3 ≠ 0 := by
    rw [← e 2 (by simp only [side566666,Set.mem_ofPred_eq]; decide)]
    exact (show w 2 ≠ w 3 from ok 2).symm
  have cases : ∀ a : Ink, a ≠ 0 → a = ink 1 ∨ a = ink 2 ∨ a = ink 3 := by decide +kernel
  rw [shape] at ok ⊢
  intro W _ H z dv
  rcases cases _ h with r|r|r <;> rw [r] at ok ⊢
  · exact Choice.apply (side566666_1 (w 4) (w 6) (w 8) (w 10) ok)
      flankTurns566666 dv
  · exact Choice.apply (side566666_2 (w 4) (w 6) (w 8) (w 10) ok)
      flankTurns566666 dv
  · exact Choice.apply (side566666_3 (w 4) (w 6) (w 8) (w 10) ok)
      flankTurns566666 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
