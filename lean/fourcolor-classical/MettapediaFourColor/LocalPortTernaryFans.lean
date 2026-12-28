import MettapediaFourColor.LocalPortTernaryBelt

/-!
# A hexagon between two pentagonal pairs and open ends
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
def splitFan : Fin 7 → ℕ := ![0,5,5,6,5,5,0]

set_option maxRecDepth 32768 in
theorem splitFan_works : Works (n := 2) splitFan := by
  apply works _ 8 7 <;> decide +kernel

def shortFan : Fin 6 → ℕ := ![0,5,5,5,0,0]

set_option maxRecDepth 32768 in
theorem shortFan_works : Works (n := 1) shortFan := by
  apply works _ 6 6 <;> decide +kernel

def fourFan : Fin 7 → ℕ := ![0,5,5,5,5,0,0]

set_option maxRecDepth 32768 in
theorem fourFan_works : Works (n := 2) fourFan := by
  apply works _ 7 6 <;> decide +kernel

end Window
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
