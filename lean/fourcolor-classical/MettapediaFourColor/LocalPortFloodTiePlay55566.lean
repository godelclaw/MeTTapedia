import MettapediaFourColor.LocalPortFloodTieTurns55566

/-!
# Unmarked slots on the 55566 ring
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

def tie55566 : Set (Fin 7) := {i | i = 0 ∨ i = 2 ∨ i = 5}

theorem accept55566 : Accepts Rim55566.shell tie55566 := by
  refine name_edge (by simp only [tie55566,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one
  have shape : w = ![0, ink 1, 0, w 3, w 4, 0, w 6] := by
    funext j
    fin_cases j
    · exact e 0 (by simp only [tie55566,Set.mem_ofPred_eq]; decide)
    · exact one
    · exact e 2 (by simp only [tie55566,Set.mem_ofPred_eq]; decide)
    · rfl
    · rfl
    · exact e 5 (by simp only [tie55566,Set.mem_ofPred_eq]; decide)
    · rfl
  have check : ∀ x3 x4 x6 : Ink,
      let u : Word 7 := ![0, ink 1, 0, x3, x4, 0, x6]
      (∀ i, u i ≠ u (i+1)) → Choice Rim55566.shell u stops55566 stalls55566 := by
    decide +kernel
  rw [shape] at ok ⊢
  intro W _ H z dv
  exact Choice.apply (check (w 3) (w 4) (w 6) ok) turns55566 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
