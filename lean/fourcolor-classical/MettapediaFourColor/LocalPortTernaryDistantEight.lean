import MettapediaFourColor.LocalPortTernaryStage

/-!
# Gaps two, three and three on an octagon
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

def distantEight : Layout 3 13 := ⟨![1,2,1,2,2,1,2,2],![0,1,3,4,6,8,9,11]⟩

theorem distantEight_order : Row.Numbered distantEight := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

private def row1 : ℕ := rimValue% (sweep 12 (fitting distantEight) (rounds 12 1))

private theorem step1 : sweep 12 (fitting distantEight) (rounds 12 1) = row1 := by
  decide +kernel

private theorem valid1 : Sound distantEight.Ready row1 := by
  rw [← step1]
  exact sweep_sound _ (fitting_sound distantEight)

private def row2 : ℕ := rimValue% (sweep 12 row1 (rounds 12 1))

private theorem step2 : sweep 12 row1 (rounds 12 1) = row2 := by
  decide +kernel

private theorem valid2 : Sound distantEight.Ready row2 := by
  rw [← step2]
  exact sweep_sound _ valid1

private def row3 : ℕ := rimValue% (sweep 12 row2 (rounds 12 1))

private theorem step3 : sweep 12 row2 (rounds 12 1) = row3 := by
  decide +kernel

private theorem valid3 : Sound distantEight.Ready row3 := by
  rw [← step3]
  exact sweep_sound _ valid2

private def row4 : ℕ := rimValue% (sweep 12 row3 (rounds 12 1))

private theorem step4 : sweep 12 row3 (rounds 12 1) = row4 := by
  decide +kernel

private theorem valid4 : Sound distantEight.Ready row4 := by
  rw [← step4]
  exact sweep_sound _ valid3

theorem distantEight_test : check 12 (sweep 12 row4 (rounds 12 1)) = 0 := by
  decide +kernel

theorem distantEight_repair : Row.Repair distantEight :=
  route (sweep_sound (rounds 12 1) valid4) distantEight_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
