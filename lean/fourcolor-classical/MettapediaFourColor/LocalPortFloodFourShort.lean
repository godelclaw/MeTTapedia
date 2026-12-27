import MettapediaFourColor.LocalPortFloodPairsReturn

/-!
# Four pentagonal neighbours and one hexagon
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
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

theorem way012021 : Reaches arcSix.Ready (digits 012021) := by
  refine one_turn arcSix 012021 2 0
    [(012023, 023131), (212021, 230130)]
    [] (by decide +kernel) ?_
  simp

theorem way012031 : Reaches arcSix.Ready (digits 012031) := by
  refine one_turn arcSix 012031 3 0
    [(012032, 023121), (312031, 120320)]
    [] (by decide +kernel) ?_
  simp

theorem way012013 : Reaches arcSix.Ready (digits 012013) := by
  refine one_turn arcSix 012013 2 0
    [(212013, 130320)]
    [012031] (by decide +kernel) ?_
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact way012031

end Flood

end
end FourColor.Augment.Local.Port.Height
