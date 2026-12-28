import MettapediaFourColor.LocalPortTernaryRunFive

/-!
# Shorter sides of the same two-ended move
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

open EvenWheelBoundaryReading
variable {n : ℕ}


def runMixed : Layout 0 9 := arcLayout 7 ![1,2,3,1,0]
def runMirror : Layout 0 9 := arcLayout 7 ![1,3,2,1,0]
def runShort : Layout 0 8 := arcLayout 6 ![1,2,2,1,0]

theorem runMixed_span : Arc.Span runMixed := by
  refine ⟨?_,by decide +kernel,fun _ => rfl⟩
  intro i
  fin_cases i <;> decide +kernel

theorem runMirror_span : Arc.Span runMirror := by
  refine ⟨?_,by decide +kernel,fun _ => rfl⟩
  intro i
  fin_cases i <;> decide +kernel

theorem runShort_span : Arc.Span runShort := by
  refine ⟨?_,by decide +kernel,fun _ => rfl⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem runMixed_exchange : Arc.DoubleVia runMixed 1 6 :=
  double_via runMixed 1 6 (rounds 8 2) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem runMirror_exchange : Arc.DoubleVia runMirror 1 6 :=
  double_via runMirror 1 6 (rounds 8 2) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem runShort_exchange : Arc.DoubleVia runShort 1 5 :=
  double_via runShort 1 5 (rounds 7 2) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
