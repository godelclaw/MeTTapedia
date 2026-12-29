import MettapediaFourColor.LocalPortTernaryBelt
import MettapediaFourColor.LocalPortTernaryBranchArc
import MettapediaFourColor.LocalPortTernaryRunShort

/-!
# The two orientations of a six and a seven at a pentagonal bend

Only the seam on the seven side is prescribed. The fifth spoke
remains in the exterior and its degree is unrestricted.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Ternary
set_option maxRecDepth 32768
set_option Elab.async false

def elbow_short : Fin 5 → ℕ := ![0,5,6,6,5]

theorem elbow_short_works : Window.Works (n := 0) elbow_short := by
  apply Window.works _ 7 4 <;> decide +kernel

theorem elbow_left : Arc.Via runMirror 1 :=
  arc_via runMirror 1 [] (rounds 8 4) (by decide) (by decide) (by decide +kernel)

theorem elbow_right : Arc.Via runMixed 6 :=
  arc_via runMixed 6 [] (rounds 8 4) (by decide) (by decide) (by decide +kernel)

end FourColor.Augment.Local.Port.Wheel.Parallel.Ternary
