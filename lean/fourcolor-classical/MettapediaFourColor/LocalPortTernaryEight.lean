import MettapediaFourColor.LocalPortTernarySeven

/-!
# An octagon with three pentagons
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

def splitEight : Layout 3 13 := ⟨![1,1,2,2,1,2,2,2],![0,1,2,4,6,7,9,11]⟩

theorem splitEight_order : Row.Numbered splitEight := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem splitEight_test : check 12 (sweep 12 (fitting splitEight) (rounds 12 4)) = 0 := by
  decide +kernel

theorem splitEight_repair : Row.Repair splitEight :=
  repair splitEight _ splitEight_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
