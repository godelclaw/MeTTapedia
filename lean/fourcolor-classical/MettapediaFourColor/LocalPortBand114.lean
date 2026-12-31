import MettapediaFourColor.LocalPortBandRule

/-!
# Three pentagons on a nonagon with gaps 1, 1, 4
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

def at114 : Layout 4 15 := ⟨![1,2,1,2,1,2,2,2,2],![0,1,3,4,6,7,9,11,13]⟩

theorem at114_order : Row.Numbered at114 := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

bandClosure 14 at114 in 19 yields at114_repair

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
