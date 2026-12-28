import MettapediaFourColor.LocalPortTernaryStageRule

/-!
# Two pentagons 4 steps apart at an octagon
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

def spacingFour : Layout 3 14 := ⟨![1,2,2,2,1,2,2,2],![0,1,3,5,7,8,10,12]⟩

theorem spacingFour_order : Row.Numbered spacingFour := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

rimStage 13 spacingFour row1 valid1 from (fitting spacingFour) by (fitting_sound spacingFour)
rimStage 13 spacingFour row2 valid2 from row1 by valid1
rimStage 13 spacingFour row3 valid3 from row2 by valid2
rimStage 13 spacingFour row4 valid4 from row3 by valid3
rimStage 13 spacingFour row5 valid5 from row4 by valid4
rimStage 13 spacingFour row6 valid6 from row5 by valid5
rimStage 13 spacingFour row7 valid7 from row6 by valid6
rimStage 13 spacingFour row8 valid8 from row7 by valid7

theorem spacingFour_test : check 13 (sweep 13 row8 (rounds 13 1)) = 0 := by
  decide +kernel

theorem spacingFour_repair : Row.Repair spacingFour :=
  route (sweep_sound (rounds 13 1) valid8) spacingFour_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
