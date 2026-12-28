import MettapediaFourColor.LocalPortTernaryNine

/-!
# A nonagon with three pairs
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

def tripleNine : Layout 4 12 := ⟨![1,1,2,1,1,2,1,1,2],![0,1,2,4,5,6,8,9,10]⟩

theorem tripleNine_order : Row.Numbered tripleNine := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem tripleNine_test : check 11 (sweep 11 (fitting tripleNine) (rounds 11 4)) = 0 := by
  decide +kernel

theorem tripleNine_repair : Row.Repair tripleNine :=
  route (sweep_sound (rounds 11 4) (fitting_sound tripleNine)) tripleNine_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
