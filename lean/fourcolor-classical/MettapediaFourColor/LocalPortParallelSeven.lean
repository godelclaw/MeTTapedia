import MettapediaFourColor.LocalPortParallelWheel
import MettapediaFourColor.LocalPortShort

/-!
# Seven rounds suffice without an initial contraction
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

open Rim56666 (shell)

set_option maxRecDepth 8192 in
theorem seven : legal 9 &&& away 9 (grow 9 (seed shell) 7) = 0 := by
  decide +kernel

/-- This covers every proper nine-site field in every exterior admitting
the separating cuts. No equality of selected boundary colours is needed. -/
theorem wheel : Row.Repair shell :=
  route (seed_sound _) 7 seven

end
end FourColor.Augment.Local.Port.Wheel.Parallel
