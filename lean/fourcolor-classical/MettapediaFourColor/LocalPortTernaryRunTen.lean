import MettapediaFourColor.LocalPortTernaryStageRule

/-!
# A four-run and a pair on a decagon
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

def runTen : Layout 5 14 := ⟨![1,1,1,1,2,2,1,1,2,2],![0,1,2,3,4,6,8,9,10,12]⟩

theorem runTen_order : Row.Numbered runTen := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

rimStage 13 runTen row1 valid1 from (fitting runTen) by (fitting_sound runTen)
rimStage 13 runTen row2 valid2 from row1 by valid1

theorem runTen_test : check 13 (sweep 13 row2 (rounds 13 1)) = 0 := by
  decide +kernel

theorem runTen_repair : Row.Repair runTen :=
  route (sweep_sound (rounds 13 1) valid2) runTen_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
