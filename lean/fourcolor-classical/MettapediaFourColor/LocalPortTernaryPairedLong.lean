import MettapediaFourColor.LocalPortTernaryEight

/-!
# A pair and a third five on an octagon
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

def pairedLong : Layout 3 13 := ⟨![1,1,2,2,2,2,1,2],![0,1,2,4,6,8,10,11]⟩

theorem pairedLong_order : Row.Numbered pairedLong := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem pairedLong_test : check 12 (sweep 12 (fitting pairedLong) (rounds 12 5)) = 0 := by
  decide +kernel

theorem pairedLong_repair : Row.Repair pairedLong :=
  repair pairedLong _ pairedLong_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
