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

def pairedFar : Layout 4 13 := ⟨![2,2,1,2,1,1,2,1,1],![0,2,4,5,7,8,9,11,12]⟩

theorem pairedFar_order : Row.Numbered pairedFar := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem pairedFar_test : check 12 (sweep 12 (fitting pairedFar) (rounds 12 5)) = 0 := by
  decide +kernel

theorem pairedFar_repair : Row.Repair pairedFar :=
  repair pairedFar _ pairedFar_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
