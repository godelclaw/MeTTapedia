import MettapediaFourColor.LocalPortTernarySeamSeven
import MettapediaFourColor.LocalPortRimReflect

/-!
# Either orientation from one calculation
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

def otherSeven : Layout 2 14 := ⟨![2,3,1,2,2,2,2],![0,2,5,6,8,10,12]⟩

theorem otherSeven_order : Row.Numbered otherSeven := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem otherSeven_via : otherSeven.Via 2 := by
  apply seamSeven.flip_via 2 6 _ 1 2 (by decide +kernel) seamSeven_via
  unfold Layout.Joined
  decide +kernel

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
