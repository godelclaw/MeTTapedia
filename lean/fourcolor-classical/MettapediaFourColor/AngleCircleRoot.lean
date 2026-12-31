import MettapediaFourColor.AngleCircleSearch

/-!
# First test from the two ends of a directed edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

open Lean Elab Term in
elab "initialAngles%" : term => return Search.expr (Search.forecast rootMoves starts 9)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Name the shared tree once. The proof checks every initial opposition.
noncomputable def first : Book := initialAngles%

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
