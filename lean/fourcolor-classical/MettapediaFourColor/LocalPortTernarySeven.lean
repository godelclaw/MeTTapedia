import MettapediaFourColor.LocalPortTernaryStage

/-!
# A heptagon with two separated pentagons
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

def splitSeven : Layout 2 12 := ⟨![1,2,2,1,2,2,2],![0,1,3,5,6,8,10]⟩

theorem splitSeven_order : Row.Numbered splitSeven := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem splitSeven_test : check 11 (sweep 11 (fitting splitSeven) (rounds 11 4)) = 0 := by
  decide +kernel

theorem splitSeven_repair : Row.Repair splitSeven :=
  repair splitSeven _ splitSeven_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
