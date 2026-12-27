import MettapediaFourColor.LocalPortTernaryMirror

/-!
# A nonagon with two pairs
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

def splitNine : Layout 4 14 := ⟨![1,1,2,2,1,1,2,2,2],![0,1,2,4,6,7,8,10,12]⟩

theorem splitNine_order : Row.Numbered splitNine := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

private def row1 : ℕ := rimValue% (sweep 13 (fitting splitNine) (rounds 13 1))

private theorem step1 : sweep 13 (fitting splitNine) (rounds 13 1) = row1 := by
  decide +kernel

private theorem valid1 : Sound splitNine.Ready row1 := by
  rw [← step1]
  exact sweep_sound _ (fitting_sound splitNine)

private def row2 : ℕ := rimValue% (sweep 13 row1 (rounds 13 1))

private theorem step2 : sweep 13 row1 (rounds 13 1) = row2 := by
  decide +kernel

private theorem valid2 : Sound splitNine.Ready row2 := by
  rw [← step2]
  exact sweep_sound _ valid1

private def row3 : ℕ := rimValue% (sweep 13 row2 (rounds 13 1))

private theorem step3 : sweep 13 row2 (rounds 13 1) = row3 := by
  decide +kernel

private theorem valid3 : Sound splitNine.Ready row3 := by
  rw [← step3]
  exact sweep_sound _ valid2

private def row4 : ℕ := rimValue% (sweep 13 row3 (rounds 13 1))

private theorem step4 : sweep 13 row3 (rounds 13 1) = row4 := by
  decide +kernel

private theorem valid4 : Sound splitNine.Ready row4 := by
  rw [← step4]
  exact sweep_sound _ valid3

theorem splitNine_test : check 13 (sweep 13 row4 (rounds 13 1)) = 0 := by
  decide +kernel

theorem splitNine_repair : Row.Repair splitNine :=
  route (sweep_sound (rounds 13 1) valid4) splitNine_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
