import MettapediaFourColor.LocalPortTernaryAcross

/-!
# Five low neighbours between two exposed vertices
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
def rim55565 : Fin 7 → ℕ := ![0,5,5,5,6,5,0]

set_option maxRecDepth 32768 in
theorem rim55565_works : Works (n := 2) rim55565 := by
  apply works _ 8 7 <;> decide +kernel

def rim56555 : Fin 7 → ℕ := ![0,5,6,5,5,5,0]

set_option maxRecDepth 32768 in
theorem rim56555_works : Works (n := 2) rim56555 := by
  apply works _ 8 7 <;> decide +kernel

def rim55665 : Fin 7 → ℕ := ![0,5,5,6,6,5,0]

set_option maxRecDepth 32768 in
theorem rim55665_works : Works (n := 2) rim55665 := by
  apply works _ 9 7 <;> decide +kernel

def rim56655 : Fin 7 → ℕ := ![0,5,6,6,5,5,0]

set_option maxRecDepth 32768 in
theorem rim56655_works : Works (n := 2) rim56655 := by
  apply works _ 9 7 <;> decide +kernel

def rim55655 : Fin 7 → ℕ := ![0,5,5,6,5,5,0]

set_option maxRecDepth 32768 in
theorem rim55655_works : Works (n := 2) rim55655 := by
  apply works _ 8 7 <;> decide +kernel

end Window
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
