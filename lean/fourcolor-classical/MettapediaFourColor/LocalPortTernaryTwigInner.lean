import MettapediaFourColor.LocalPortTernaryTwig

/-!
# The three seams touching the triangle at a pentagon branch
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

set_option maxRecDepth 32768
set_option Elab.async false

theorem twig_inner : twig.Via 2 :=
  via twig 2 [] (rounds 8 3) (by decide) (by decide) (by decide +kernel)

theorem twig_outer : twig.Via 4 := by
  apply twig.flip_via 0 1 _ 2 4 (by decide +kernel) twig_inner
  unfold Layout.Joined
  decide +kernel

theorem twig_pair : twig.Via 3 :=
  via twig 3 [] (rounds 8 3) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
