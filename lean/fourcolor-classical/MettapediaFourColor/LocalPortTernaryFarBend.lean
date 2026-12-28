import MettapediaFourColor.LocalPortTernaryTransfer

/-!
# Movable seams for the link 6766555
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

def farBend : Layout 2 12 := ⟨![2,3,2,2,1,1,1],![0,2,5,7,9,10,11]⟩

theorem farBend_order : Row.Numbered farBend := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem farBend_left : farBend.Via 1 :=
  via farBend 1 [] (rounds 11 4) (by decide) (by decide) (by decide +kernel)

theorem farBend_right : farBend.Via 2 :=
  via farBend 2 [] (rounds 11 4) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
