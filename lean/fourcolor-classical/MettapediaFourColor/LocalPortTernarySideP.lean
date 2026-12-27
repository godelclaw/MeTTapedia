import MettapediaFourColor.LocalPortTernaryRepair

/-!
# The reflected pentagonal side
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

def sideP : Layout 0 8 := ⟨![3,2,1,1,1],![0,3,5,6,7]⟩

theorem sideP_order : Row.Numbered sideP := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem sideP_test : check 7 (sweep 7 (fitting sideP) (rounds 7 3)) = 0 := by
  decide +kernel

theorem sideP_repair : Row.Repair sideP :=
  repair sideP _ sideP_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
