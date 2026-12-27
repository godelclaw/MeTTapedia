import MettapediaFourColor.LocalPortFloodTieTurns56556

/-!
# Unmarked slots on the 56556 ring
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

def tie56556 : Set (Fin 7) := {i | i = 0 ∨ i = 4}

theorem accept56556 : Accepts Rim56556.shell tie56556 := by
  refine name_edge (by simp only [tie56556,Set.mem_ofPred_eq]; decide) ?_
  intro w ok e one
  have shape : w = ![0, ink 1, w 2, w 3, 0, w 5, w 6] := by
    funext j
    fin_cases j
    · exact e 0 (by simp only [tie56556,Set.mem_ofPred_eq]; decide)
    · exact one
    · rfl
    · rfl
    · exact e 4 (by simp only [tie56556,Set.mem_ofPred_eq]; decide)
    · rfl
    · rfl
  have check : ∀ x2 x3 x5 x6 : Ink,
      let u : Word 7 := ![0, ink 1, x2, x3, 0, x5, x6]
      (∀ i, u i ≠ u (i+1)) → Choice Rim56556.shell u stops56556 stalls56556 := by
    decide +kernel
  rw [shape] at ok ⊢
  intro W _ H z dv
  exact Choice.apply (check (w 2) (w 3) (w 5) (w 6) ok) turns56556 dv

end Flood

end
end FourColor.Augment.Local.Port.Height
