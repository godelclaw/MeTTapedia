import MettapediaFourColor.LocalPortTernaryTransfer

/-!
# A seven with a movable seam on either side of the second seven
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

def pairedBend : Layout 2 12 := ⟨![2,3,2,1,1,2,1],![0,2,5,7,8,9,11]⟩

theorem pairedBend_order : Row.Numbered pairedBend := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem pairedBend_left : pairedBend.Via 1 :=
  via pairedBend 1 [] (rounds 11 4) (by decide) (by decide) (by decide +kernel)

theorem pairedBend_right : pairedBend.Via 2 :=
  via pairedBend 2 [] (rounds 11 4) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
