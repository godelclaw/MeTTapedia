import MettapediaFourColor.LocalPortTernaryStageRule

/-!
# Four consecutive pentagons on a nonagon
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

def runNine : Layout 4 14 := ⟨![1,1,1,1,2,2,2,2,2],![0,1,2,3,4,6,8,10,12]⟩

theorem runNine_order : Row.Numbered runNine := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

rimStage 13 runNine row1 valid1 from (fitting runNine) by (fitting_sound runNine)
rimStage 13 runNine row2 valid2 from row1 by valid1
rimStage 13 runNine row3 valid3 from row2 by valid2
rimStage 13 runNine row4 valid4 from row3 by valid3

theorem runNine_test : check 13 (sweep 13 row4 (rounds 13 1)) = 0 := by
  decide +kernel

theorem runNine_repair : Row.Repair runNine :=
  route (sweep_sound (rounds 13 1) valid4) runNine_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
