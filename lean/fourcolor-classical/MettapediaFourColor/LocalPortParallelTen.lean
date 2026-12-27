import MettapediaFourColor.LocalPortFixedSeed

/-!
# Ten rounds at a hexagon with one pentagonal neighbour
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

set_option maxRecDepth 8192 in
theorem ten : legal 10 &&& away 10 (grow 10 (hexSeed hex) 10) = 0 := by
  decide +kernel

theorem hex_repair : Row.Repair hex :=
  route (hex_sound _) 10 ten

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
