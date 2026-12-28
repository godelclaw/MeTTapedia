import MettapediaFourColor.LocalPortTernaryStageRule

/-!
# Two pentagons 3 steps apart at an octagon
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

def spacingThree : Layout 3 14 := ⟨![1,2,2,1,2,2,2,2],![0,1,3,5,6,8,10,12]⟩

theorem spacingThree_order : Row.Numbered spacingThree := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

rimStage 13 spacingThree row1 valid1 from (fitting spacingThree) by (fitting_sound spacingThree)
rimStage 13 spacingThree row2 valid2 from row1 by valid1
rimStage 13 spacingThree row3 valid3 from row2 by valid2
rimStage 13 spacingThree row4 valid4 from row3 by valid3
rimStage 13 spacingThree row5 valid5 from row4 by valid4
rimStage 13 spacingThree row6 valid6 from row5 by valid5
rimStage 13 spacingThree row7 valid7 from row6 by valid6
rimStage 13 spacingThree row8 valid8 from row7 by valid7

theorem spacingThree_test : check 13 (sweep 13 row8 (rounds 13 1)) = 0 := by
  decide +kernel

theorem spacingThree_repair : Row.Repair spacingThree :=
  route (sweep_sound (rounds 13 1) valid8) spacingThree_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
