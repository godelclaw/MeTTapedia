import MettapediaFourColor.LocalPortBandRule

/-!
# Three pentagons on a nonagon with gaps 1, 2, 3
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

def at123 : Layout 4 15 := ⟨![1,2,1,2,2,1,2,2,2],![0,1,3,4,6,8,9,11,13]⟩

theorem at123_order : Row.Numbered at123 := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

bandClosure 14 at123 in 21 yields at123_repair

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
