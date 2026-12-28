import MettapediaFourColor.LocalPortTernarySole
import MettapediaFourColor.LocalPortRimReflect

/-!
# Both orientations of the pentagon transfer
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

def shortMirror : Layout 0 10 := ⟨![2,3,1,2,2],![0,2,5,6,8]⟩

theorem shortMirror_order : Row.Numbered shortMirror := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem longSide_back : longSide.Via 2 := by
  apply longSide.flip_via 2 7 _ 1 2 (by decide +kernel) longSide_via
  unfold Layout.Joined
  decide +kernel

theorem shortMirror_via : shortMirror.Via 2 := by
  apply shortSide.flip_via 2 6 _ 1 2 (by decide +kernel) shortSide_via
  unfold Layout.Joined
  decide +kernel

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
