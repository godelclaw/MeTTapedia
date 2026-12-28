import MettapediaFourColor.LocalPortTernarySeven

/-!
# Alternating pentagons and hexagons around an octagon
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

def alternatingEight : Layout 3 12 := ⟨![1,2,1,2,1,2,1,2],![0,1,3,4,6,7,9,10]⟩

theorem alternatingEight_order : Row.Numbered alternatingEight := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem alternatingEight_test : check 11 (sweep 11 (fitting alternatingEight) (rounds 11 4)) = 0 := by
  decide +kernel

theorem alternatingEight_repair : Row.Repair alternatingEight :=
  repair alternatingEight _ alternatingEight_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
