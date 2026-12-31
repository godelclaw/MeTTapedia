import MettapediaFourColor.LocalPortBandRule

/-!
# Three pentagons on a nonagon with gaps 0, 1, 5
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

def at015 : Layout 4 15 := ⟨![1,1,2,1,2,2,2,2,2],![0,1,2,4,5,7,9,11,13]⟩

theorem at015_order : Row.Numbered at015 := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

bandClosure 14 at015 in 15 yields at015_repair

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
