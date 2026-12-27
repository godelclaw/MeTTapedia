import MettapediaFourColor.LocalPortParallelFit

/-!
# Numbering the outer rim of the six-petal wheel
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def hex : Layout 1 11 := ⟨![1,2,2,2,2,2],![0,1,3,5,7,9]⟩

theorem numbered : Row.Numbered hex := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

end
end FourColor.Augment.Local.Port.Wheel.Parallel
