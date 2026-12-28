import MettapediaFourColor.LocalPortTernaryTransfer

/-!
# Movable seams for the link 6765655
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

def mirrorBend : Layout 2 12 := ⟨![2,3,2,1,2,1,1],![0,2,5,7,8,10,11]⟩

theorem mirrorBend_order : Row.Numbered mirrorBend := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem mirrorBend_left : mirrorBend.Via 1 :=
  via mirrorBend 1 [] (rounds 11 4) (by decide) (by decide) (by decide +kernel)

theorem mirrorBend_right : mirrorBend.Via 2 :=
  via mirrorBend 2 [] (rounds 11 4) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
