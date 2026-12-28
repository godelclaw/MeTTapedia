import MettapediaFourColor.LocalPortTernaryTriangleRoute

/-!
# Moving the middle seam opposite an opened spoke
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open EvenWheelBoundaryReading

def opening : Word 10 → Prop :=
  TriangleStart [0,2,3,4] [0,6,7,8] [4,5,6]

set_option maxRecDepth 32768
set_option Elab.async false

theorem middle_via (w : Word 10) (ok : Proper w) (op : opening w) :
    Reaches (RimStep.Lift 5 (Reaches (Arc.Ready runFive))) w :=
  triangle_route (sweep_sound (rounds 9 8)
    (moved_sound (j := 5) (by decide) (by decide) (exposed_sound runFive)))
    (l := [0,2,3,4]) (r := [0,6,7,8]) (s := [4,5,6]) (by decide +kernel) w ok op

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
