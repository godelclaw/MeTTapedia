import MettapediaFourColor.LocalPortTernaryStage

/-!
# Four alternate pentagons on a nonagon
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

def everyOtherNine : Layout 4 14 := ⟨![1,2,1,2,1,2,1,2,2],![0,1,3,4,6,7,9,10,12]⟩

theorem everyOtherNine_order : Row.Numbered everyOtherNine := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

private def row1 : ℕ := rimValue% (sweep 13 (fitting everyOtherNine) (rounds 13 1))

private theorem step1 : sweep 13 (fitting everyOtherNine) (rounds 13 1) = row1 := by
  decide +kernel

private theorem valid1 : Sound everyOtherNine.Ready row1 := by
  rw [← step1]
  exact sweep_sound _ (fitting_sound everyOtherNine)

private def row2 : ℕ := rimValue% (sweep 13 row1 (rounds 13 1))

private theorem step2 : sweep 13 row1 (rounds 13 1) = row2 := by
  decide +kernel

private theorem valid2 : Sound everyOtherNine.Ready row2 := by
  rw [← step2]
  exact sweep_sound _ valid1

private def row3 : ℕ := rimValue% (sweep 13 row2 (rounds 13 1))

private theorem step3 : sweep 13 row2 (rounds 13 1) = row3 := by
  decide +kernel

private theorem valid3 : Sound everyOtherNine.Ready row3 := by
  rw [← step3]
  exact sweep_sound _ valid2

private def row4 : ℕ := rimValue% (sweep 13 row3 (rounds 13 1))

private theorem step4 : sweep 13 row3 (rounds 13 1) = row4 := by
  decide +kernel

private theorem valid4 : Sound everyOtherNine.Ready row4 := by
  rw [← step4]
  exact sweep_sound _ valid3

private def row5 : ℕ := rimValue% (sweep 13 row4 (rounds 13 1))

private theorem step5 : sweep 13 row4 (rounds 13 1) = row5 := by
  decide +kernel

private theorem valid5 : Sound everyOtherNine.Ready row5 := by
  rw [← step5]
  exact sweep_sound _ valid4

private def row6 : ℕ := rimValue% (sweep 13 row5 (rounds 13 1))

private theorem step6 : sweep 13 row5 (rounds 13 1) = row6 := by
  decide +kernel

private theorem valid6 : Sound everyOtherNine.Ready row6 := by
  rw [← step6]
  exact sweep_sound _ valid5

private def row7 : ℕ := rimValue% (sweep 13 row6 (rounds 13 1))

private theorem step7 : sweep 13 row6 (rounds 13 1) = row7 := by
  decide +kernel

private theorem valid7 : Sound everyOtherNine.Ready row7 := by
  rw [← step7]
  exact sweep_sound _ valid6

theorem everyOtherNine_test : check 13 (sweep 13 row7 (rounds 13 1)) = 0 := by
  decide +kernel

theorem everyOtherNine_repair : Row.Repair everyOtherNine :=
  route (sweep_sound (rounds 13 1) valid7) everyOtherNine_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
