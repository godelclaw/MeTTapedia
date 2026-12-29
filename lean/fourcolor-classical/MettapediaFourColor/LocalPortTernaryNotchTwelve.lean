import MettapediaFourColor.LocalPortTernaryBelt

/-!
# Pentagonal spokes around a hub of degree 12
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
def notchTwelve : Fin 12 → ℕ := ![0,5,5,5,5,5,5,5,5,5,5,5]

set_option maxRecDepth 32768 in
theorem notchTwelve_works : Works (n := 7) notchTwelve := by
  apply works _ 12 3 <;> decide +kernel

end Window
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
