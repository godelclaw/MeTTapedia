import MettapediaFourColor.LocalPortTernaryBelt

/-!
# Three small openings for adjacent pentagons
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
def crownFive : Fin 5 → ℕ := ![0,5,5,5,0]

set_option maxRecDepth 32768 in
theorem crownFive_works : Works (n := 0) crownFive := by
  apply works _ 5 9 <;> decide +kernel

def bendFive : Fin 6 → ℕ := ![0,5,5,6,5,0]

set_option maxRecDepth 32768 in
theorem bendFive_works : Works (n := 1) bendFive := by
  apply works _ 7 9 <;> decide +kernel

def turnBackFive : Fin 6 → ℕ := ![0,5,6,5,5,0]

set_option maxRecDepth 32768 in
theorem turnBackFive_works : Works (n := 1) turnBackFive := by
  apply works _ 7 9 <;> decide +kernel

end Window
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
