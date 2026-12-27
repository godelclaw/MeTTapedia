import MettapediaFourColor.LocalPortFloodWheel

/-!
# The gap in the ordered boundary for one or three consecutive pentagonal petals
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts

variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast

section
open Rim56666

def oneRun (i : Fin 9) := i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 7

theorem oneRun_pattern : Pattern shell pick oneRun := by
  constructor
  · unfold Marks oneRun
    simp only [chosen]
    decide +kernel
  · unfold Touches oneRun Near
    decide +kernel
  · unfold First Twin Layout.Joined oneRun Near
    decide +kernel
  · unfold Paths Quick Arc Near Layout.Joined oneRun
    decide +kernel
  · refine ⟨fun i => if i = 0 then 9 else i.val,?_⟩
    unfold Order Forward oneRun Near
    decide +kernel

end


section
open Rim55566

def threeRun (i : Fin 7) := i = 0 ∨ i = 3 ∨ i = 5

theorem threeRun_pattern : Pattern shell pick threeRun := by
  constructor
  · unfold Marks threeRun
    simp only [chosen]
    decide +kernel
  · unfold Touches threeRun Near
    decide +kernel
  · unfold First Twin Layout.Joined threeRun Near
    decide +kernel
  · unfold Paths Quick Arc Near Layout.Joined threeRun
    decide +kernel
  · refine ⟨fun i => if i = 0 then 7 else i.val,?_⟩
    unfold Order Forward threeRun Near
    decide +kernel

end

end Flood

end
end FourColor.Augment.Local.Port.Height
