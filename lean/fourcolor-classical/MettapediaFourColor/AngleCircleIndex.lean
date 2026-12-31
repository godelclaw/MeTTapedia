import MettapediaFourColor.AngleCircleCross

/-!
# An index for opposite rings and the second list of deadlines
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

open Lean Elab Term in
elab "indexAngles%" : term =>
  let D := Search.forecast rootMoves starts 9
  return Search.expr (Search.view (allLabels D))

open Lean Elab Term in
elab "oppositeAngles%" : term => return Search.expr Search.layers.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Group the ring labels by the four entries shared across an edge.
noncomputable def indexBook : Book := indexAngles%

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
-- Quote a single decision tree, including its proposed pruning times.
noncomputable def second : Book := oppositeAngles%

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
