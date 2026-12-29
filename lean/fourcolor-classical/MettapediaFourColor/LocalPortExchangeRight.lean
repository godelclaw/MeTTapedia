import MettapediaFourColor.LocalPortExchangeHinge

/-!
# Closure on 42 intermediate fields
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Closure
namespace Hinge

set_option maxHeartbeats 1500000 in
-- The kernel evaluates all three component partitions on each retained field.
theorem runRight : run 3 fromRight = true := by decide +kernel

end Hinge

end Closure

end
end FourColor.Augment.Local.Port.Vertex.Exchange
