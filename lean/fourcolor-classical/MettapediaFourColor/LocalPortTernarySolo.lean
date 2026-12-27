import MettapediaFourColor.LocalPortTernaryStage

/-!
# A heptagon touching a pentagon with all other rim degrees at most six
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

def soloSeven : Layout 2 13 := ⟨![1,2,2,2,2,2,2],![0,1,3,5,7,9,11]⟩

theorem soloSeven_order : Row.Numbered soloSeven := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

private def row1 : ℕ := rimValue% (sweep 12 (fitting soloSeven) (rounds 12 2))

private theorem step1 : sweep 12 (fitting soloSeven) (rounds 12 2) = row1 := by
  decide +kernel

private theorem valid1 : Sound soloSeven.Ready row1 := by
  rw [← step1]
  exact sweep_sound _ (fitting_sound soloSeven)

private def row2 : ℕ := rimValue% (sweep 12 row1 (rounds 12 2))

private theorem step2 : sweep 12 row1 (rounds 12 2) = row2 := by
  decide +kernel

private theorem valid2 : Sound soloSeven.Ready row2 := by
  rw [← step2]
  exact sweep_sound _ valid1

private def row3 : ℕ := rimValue% (sweep 12 row2 (rounds 12 2))

private theorem step3 : sweep 12 row2 (rounds 12 2) = row3 := by
  decide +kernel

private theorem valid3 : Sound soloSeven.Ready row3 := by
  rw [← step3]
  exact sweep_sound _ valid2

theorem soloSeven_test : check 12 (sweep 12 row3 (rounds 12 1)) = 0 := by
  decide +kernel

theorem soloSeven_repair : Row.Repair soloSeven :=
  route (sweep_sound (rounds 12 1) valid3) soloSeven_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
