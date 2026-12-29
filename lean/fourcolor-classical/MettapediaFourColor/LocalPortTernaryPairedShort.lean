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

def pairedShort : Layout 3 13 := ⟨![1,1,2,1,2,2,2,2],![0,1,2,4,5,7,9,11]⟩

theorem pairedShort_order : Row.Numbered pairedShort := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem pairedShort_test : check 12 (sweep 12 (fitting pairedShort) (rounds 12 5)) = 0 := by
  decide +kernel

theorem pairedShort_repair : Row.Repair pairedShort :=
  repair pairedShort _ pairedShort_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
