import MettapediaFourColor.LocalPortTernaryBelt

/-!
# Two separate pentagonal runs with a common exterior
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

open Fin.NatCast

namespace Window
def twoRuns : Fin 8 → ℕ := ![0,5,5,5,0,5,5,5]

set_option maxRecDepth 32768 in
theorem twoRuns_works : Works (n := 3) twoRuns := by
  apply works _ 9 8 <;> decide +kernel

end Window
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
