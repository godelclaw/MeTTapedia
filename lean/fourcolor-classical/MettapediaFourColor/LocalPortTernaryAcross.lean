import MettapediaFourColor.LocalPortTernaryBelt

/-!
# Two pentagons joined through a short string of hexagons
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
def acrossFive : Fin 5 → ℕ := ![0,5,6,5,0]
def acrossSix : Fin 6 → ℕ := ![0,5,6,6,5,0]

set_option maxRecDepth 32768 in
theorem acrossFive_works : Works (n := 0) acrossFive := by
  apply works _ 6 8 <;> decide +kernel

set_option maxRecDepth 32768 in
theorem acrossSix_works : Works (n := 1) acrossSix := by
  apply works _ 8 8 <;> decide +kernel

end Window
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
