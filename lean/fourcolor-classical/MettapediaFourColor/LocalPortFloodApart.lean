import MettapediaFourColor.LocalPortFloodOpen

/-!
# The pattern with two separated pentagonal neighbours
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel Rim56566
open Fin.NatCast

def twoApart (i : Fin 8) := i = 0 ∨ i = 4 ∨ i = 6

theorem twoApart_pattern : Opening shell pick twoApart := by
  constructor
  · unfold Marks twoApart
    simp only [chosen]
    decide +kernel
  · refine ⟨1,1,2,3,?_⟩
    constructor
    · unfold Flanked twoApart Near Layout.Joined
      decide +kernel
    · unfold Flanked twoApart Near Layout.Joined
      decide +kernel
    · decide +kernel
    · unfold twoApart
      decide +kernel
    · unfold Near
      decide +kernel
    · unfold Near
      decide +kernel
    · unfold Layout.Joined
      decide +kernel
    · unfold twoApart Near Layout.Joined
      decide +kernel
  · unfold First Twin Layout.Joined twoApart Near
    decide +kernel
  · unfold Paths Quick Arc Near Layout.Joined twoApart
    decide +kernel
  · refine ⟨fun i => if i = 0 then 8 else i.val,?_⟩
    unfold Order Forward twoApart Near
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
