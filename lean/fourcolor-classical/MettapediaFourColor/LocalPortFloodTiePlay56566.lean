import MettapediaFourColor.LocalPortFloodTieTurns56566

/-!
# Unmarked slots on the 56566 ring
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

def tie56566 : Set (Fin 8) := {i | i = 0 ∨ i = 3 ∨ i = 6}

theorem accept56566 : Accepts Rim56566.shell tie56566 := by
  refine name_edge (by simp only [tie56566,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one
  have shape : w = ![0, ink 1, w 2, 0, w 4, w 5, 0, w 7] := by
    funext j
    fin_cases j
    · exact e 0 (by simp only [tie56566,Set.mem_ofPred_eq]; decide)
    · exact one
    · rfl
    · exact e 3 (by simp only [tie56566,Set.mem_ofPred_eq]; decide)
    · rfl
    · rfl
    · exact e 6 (by simp only [tie56566,Set.mem_ofPred_eq]; decide)
    · rfl
  have check : ∀ x2 x4 x5 x7 : Ink,
      let u : Word 8 := ![0, ink 1, x2, 0, x4, x5, 0, x7]
      (∀ i, u i ≠ u (i+1)) → Choice Rim56566.shell u stops56566 stalls56566 := by
    decide +kernel
  rw [shape] at ok ⊢
  intro W _ H z dv
  exact Choice.apply (check (w 2) (w 4) (w 5) (w 7) ok) turns56566 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
