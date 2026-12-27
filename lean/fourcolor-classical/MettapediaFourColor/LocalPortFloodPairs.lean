import MettapediaFourColor.LocalPortFloodClusterRims

/-!
# A triangle of pentagons and three hexagons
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

theorem way01201021 : Reaches arcEight.Ready (digits 01201021) := by
  refine one_turn arcEight 01201021 3 0
    [(01231021, 130232), (02101021, 013232), (31201021, 103232)]
    [] (by decide +kernel) ?_
  simp

theorem way01201023 : Reaches arcEight.Ready (digits 01201023) := by
  refine one_turn arcEight 01201023 1 1
    [(01301023, 032312), (10201023, 031212)]
    [] (by decide +kernel) ?_
  simp

theorem way01202021 : Reaches arcEight.Ready (digits 01202021) := by
  refine one_turn arcEight 01202021 1 1
    [(01202031, 023123), (01212121, 120303), (01302021, 032132)]
    [] (by decide +kernel) ?_
  simp

theorem way01203021 : Reaches arcEight.Ready (digits 01203021) := by
  refine one_turn arcEight 01203021 3 0
    [(01203012, 023131), (31203021, 103232)]
    [] (by decide +kernel) ?_
  simp

theorem way01203023 : Reaches arcEight.Ready (digits 01203023) := by
  refine one_turn arcEight 01203023 3 0
    [(01203013, 023121), (31203020, 023131)]
    [] (by decide +kernel) ?_
  simp

theorem way10201013 : Reaches arcEight.Ready (digits 10201013) := by
  refine one_turn arcEight 10201013 3 6
    [(10201010, 021323), (10201023, 031212), (10202023, 031312),
     (20201013, 031321)]
    [] (by decide +kernel) ?_
  simp

end Flood

end
end FourColor.Augment.Local.Port.Height
