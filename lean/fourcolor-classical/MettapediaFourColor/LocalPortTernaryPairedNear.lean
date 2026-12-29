import MettapediaFourColor.LocalPortTernaryNine

/-!
# Two pairs and a singleton around a nine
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

def pairedNear : Layout 4 13 := ⟨![1,1,2,1,1,2,1,2,2],![0,1,2,4,5,6,8,9,11]⟩

theorem pairedNear_order : Row.Numbered pairedNear := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem pairedNear_test : check 12 (sweep 12 (fitting pairedNear) (rounds 12 5)) = 0 := by
  decide +kernel

theorem pairedNear_repair : Row.Repair pairedNear :=
  repair pairedNear _ pairedNear_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
