import MettapediaFourColor.LocalPortFloodTieTurns55556

/-!
# Unmarked slots on the 55556 ring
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

def tie55556 : Set (Fin 6) := {i | i = 0 ∨ i = 2}

theorem accept55556 : Accepts arcSix tie55556 := by
  refine name_edge (by simp only [tie55556,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one
  have shape : w = ![0, ink 1, 0, w 3, w 4, w 5] := by
    funext j
    fin_cases j
    · exact e 0 (by simp only [tie55556,Set.mem_ofPred_eq]; decide)
    · exact one
    · exact e 2 (by simp only [tie55556,Set.mem_ofPred_eq]; decide)
    · rfl
    · rfl
    · rfl
  have check : ∀ x3 x4 x5 : Ink,
      let u : Word 6 := ![0, ink 1, 0, x3, x4, x5]
      (∀ i, u i ≠ u (i+1)) → Choice arcSix u stops55556 stalls55556 := by
    decide +kernel
  rw [shape] at ok ⊢
  intro W _ H z dv
  exact Choice.apply (check (w 3) (w 4) (w 5) ok) turns55556 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
