import MettapediaFourColor.LocalPortTernaryTransfer

/-!
# A pentagon on a seven with its further neighbour two steps away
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

def longSide : Layout 0 11 := ⟨![2,3,2,2,2],![0,2,5,7,9]⟩
def shortSide : Layout 0 10 := ⟨![1,3,2,2,2],![0,1,4,6,8]⟩

theorem longSide_order : Row.Numbered longSide := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem shortSide_order : Row.Numbered shortSide := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem longSide_via : longSide.Via 1 :=
  via longSide 1 [] (rounds 10 5) (by decide) (by decide) (by decide +kernel)

theorem shortSide_via : shortSide.Via 1 :=
  via shortSide 1 [] (rounds 9 4) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
