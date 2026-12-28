import MettapediaFourColor.LocalPortTernaryTransfer

/-!
# Movable seams for the link 5755755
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

def sevenTie : Layout 2 11 := ⟨![1,3,1,1,3,1,1],![0,1,4,5,6,9,10]⟩

theorem sevenTie_order : Row.Numbered sevenTie := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem sevenTie_left : sevenTie.Via 1 :=
  via sevenTie 1 [] (rounds 10 4) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
