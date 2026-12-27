import MettapediaFourColor.LocalPortTernaryRepair

/-!
# Three consecutive neighbours of degrees five, seven and five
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

def gap : Layout 1 11 := ⟨![3,1,2,2,2,1],![0,3,4,6,8,10]⟩

theorem gap_order : Row.Numbered gap := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem gap_test : check 10 (sweep 10 (fitting gap) (rounds 10 5)) = 0 := by
  decide +kernel

theorem gap_repair : Row.Repair gap :=
  repair gap _ gap_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
