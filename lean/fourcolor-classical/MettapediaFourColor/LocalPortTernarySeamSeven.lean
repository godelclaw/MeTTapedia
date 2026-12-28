import MettapediaFourColor.LocalPortTernaryTransfer
import MettapediaFourColor.LocalPortTernaryStage

/-!
# A single shared pentagon and a movable seam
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

def seamSeven : Layout 2 14 := ⟨![1,3,2,2,2,2,2],![0,1,4,6,8,10,12]⟩

theorem seamSeven_order : Row.Numbered seamSeven := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

private theorem start : Sound (RimStep.Lift 1 (Reaches seamSeven.Ready)) (moved (k := 13) 1 (fitting seamSeven)) :=
  moved_sound (k := 13) (j := 1) (by decide) (by decide) (fitting_sound seamSeven)

private def front1 : ℕ := rimValue% (sweep 13 (moved (k := 13) 1 (fitting seamSeven)) (rounds 13 1))

private theorem compute1 : sweep 13 (moved (k := 13) 1 (fitting seamSeven)) (rounds 13 1) = front1 := by
  decide +kernel

private theorem valid1 : Sound (RimStep.Lift 1 (Reaches seamSeven.Ready)) front1 := by
  rw [← compute1]
  exact sweep_sound _ start

private def front2 : ℕ := rimValue% (sweep 13 front1 (rounds 13 1))

private theorem compute2 : sweep 13 front1 (rounds 13 1) = front2 := by
  decide +kernel

private theorem valid2 : Sound (RimStep.Lift 1 (Reaches seamSeven.Ready)) front2 := by
  rw [← compute2]
  exact sweep_sound _ valid1

private def front3 : ℕ := rimValue% (sweep 13 front2 (rounds 13 1))

private theorem compute3 : sweep 13 front2 (rounds 13 1) = front3 := by
  decide +kernel

private theorem valid3 : Sound (RimStep.Lift 1 (Reaches seamSeven.Ready)) front3 := by
  rw [← compute3]
  exact sweep_sound _ valid2

private def front4 : ℕ := rimValue% (sweep 13 front3 (rounds 13 1))

private theorem compute4 : sweep 13 front3 (rounds 13 1) = front4 := by
  decide +kernel

private theorem valid4 : Sound (RimStep.Lift 1 (Reaches seamSeven.Ready)) front4 := by
  rw [← compute4]
  exact sweep_sound _ valid3

private def front5 : ℕ := rimValue% (sweep 13 front4 (rounds 13 1))

private theorem compute5 : sweep 13 front4 (rounds 13 1) = front5 := by
  decide +kernel

private theorem valid5 : Sound (RimStep.Lift 1 (Reaches seamSeven.Ready)) front5 := by
  rw [← compute5]
  exact sweep_sound _ valid4

private def front6 : ℕ := rimValue% (sweep 13 front5 (rounds 13 1))

private theorem compute6 : sweep 13 front5 (rounds 13 1) = front6 := by
  decide +kernel

private theorem valid6 : Sound (RimStep.Lift 1 (Reaches seamSeven.Ready)) front6 := by
  rw [← compute6]
  exact sweep_sound _ valid5

theorem seamSeven_via : seamSeven.Via 1 :=
  route (sweep_sound (rounds 13 1) valid6) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
