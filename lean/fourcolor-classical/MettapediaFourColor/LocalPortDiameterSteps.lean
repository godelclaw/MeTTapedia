import MettapediaFourColor.LocalPortDiameterReply

/-!
# Six prescribed switches returning the same rim
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

abbrev w0 : Word 6 := ![ink 0,ink 1,ink 2,ink 0,ink 1,ink 2]
abbrev w1 : Word 6 := ![ink 3,ink 1,ink 2,ink 0,ink 1,ink 2]
abbrev w2 : Word 6 := ![ink 2,ink 1,ink 2,ink 0,ink 1,ink 3]
abbrev w3 : Word 6 := ![ink 0,ink 1,ink 2,ink 0,ink 1,ink 3]
abbrev w4 : Word 6 := ![ink 0,ink 2,ink 1,ink 0,ink 1,ink 3]
abbrev w5 : Word 6 := ![ink 0,ink 2,ink 1,ink 0,ink 1,ink 2]

theorem checks :
    Reply w1 w2 (ink 1) 0 2 1 3 0 ∧
    Reply w2 w3 (ink 2) 0 2 1 4 0 ∧
    Reply w3 w4 (ink 3) 1 4 0 3 0 ∧
    Reply w4 w5 (ink 1) 5 1 0 2 5 ∧
    Reply w5 w0 (ink 3) 1 4 0 3 0 ∧
    Forces w5 (ink 3) 0 3 ∧ TwoBlocks w0 (ink 3) 0 3 ∧
    (∀ i, change w0 (ink 3) 0 i = w1 i) := by
  decide +kernel

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
