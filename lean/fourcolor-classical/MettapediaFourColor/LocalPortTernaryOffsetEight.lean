import MettapediaFourColor.LocalPortTernarySeven

/-!
# Four pentagons with one double gap around an octagon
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

def offsetEight : Layout 3 12 := ⟨![1,1,2,1,2,2,1,2],![0,1,2,4,5,7,9,10]⟩

theorem offsetEight_order : Row.Numbered offsetEight := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem offsetEight_test : check 11 (sweep 11 (fitting offsetEight) (rounds 11 4)) = 0 := by
  decide +kernel

theorem offsetEight_repair : Row.Repair offsetEight :=
  repair offsetEight _ offsetEight_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
