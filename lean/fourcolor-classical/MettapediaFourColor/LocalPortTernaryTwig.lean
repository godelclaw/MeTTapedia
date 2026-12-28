import MettapediaFourColor.LocalPortTernaryTransfer
import MettapediaFourColor.LocalPortRimReflect

/-!
# A branch in the graph of pentagons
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

def twig : Layout 0 9 := ⟨![1,3,1,1,3],![0,1,4,5,6]⟩

theorem twig_order : Row.Numbered twig := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem twig_left : twig.Via 1 :=
  via twig 1 [] (rounds 8 3) (by decide) (by decide) (by decide +kernel)

theorem twig_right : twig.Via 0 := by
  apply twig.flip_via 0 1 _ 1 0 (by decide +kernel) twig_left
  unfold Layout.Joined
  decide +kernel

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
