import MettapediaFourColor.LocalPortTernaryMiddle
import MettapediaFourColor.LocalPortMultiArcPocket

/-!
# The exterior triangle with two retained neighbours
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

open Fin.NatCast

def leftHand : Layout 0 9 := ⟨![1,3,2,2,1],![0,1,4,6,8]⟩
def rightHand : Layout 0 9 := ⟨![2,3,1,2,1],![0,2,5,6,8]⟩
def held : Index 0 → Bool := ![false,false,false,true,true]

theorem left_numbered : Row.Numbered leftHand := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem right_numbered : Row.Numbered rightHand := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem left_plan : MultiArc.Plan held leftHand := by
  refine ⟨left_numbered.eq ▸ Row.ordered left_numbered.1,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem right_plan : MultiArc.Plan held rightHand := by
  refine ⟨right_numbered.eq ▸ Row.ordered right_numbered.1,?_⟩
  intro i
  fin_cases i <;> decide +kernel

def leftOuter : Word 9 → Prop := TriangleStart [1,2,3] [5,6,7] [3,4,5]
def rightOuter : Word 9 → Prop := TriangleStart [8,0,1] [3,4,5] [1,2,3]

set_option maxRecDepth 32768
set_option Elab.async false

theorem left_outer_via (w : Word 9) (ok : Proper w) (op : leftOuter w) :
    Reaches (RimStep.Lift 4 (Reaches (MultiArc.Ready held leftHand))) w :=
  triangle_route (sweep_sound (rounds 8 8)
    (moved_sound (j := 4) (by decide) (by decide) (touching_sound held leftHand)))
    (l := [1,2,3]) (r := [5,6,7]) (s := [3,4,5]) (by decide +kernel) w ok op

theorem right_outer_via (w : Word 9) (ok : Proper w) (op : rightOuter w) :
    Reaches (RimStep.Lift 2 (Reaches (MultiArc.Ready held rightHand))) w :=
  triangle_route (sweep_sound (rounds 8 8)
    (moved_sound (j := 2) (by decide) (by decide) (touching_sound held rightHand)))
    (l := [8,0,1]) (r := [3,4,5]) (s := [1,2,3]) (by decide +kernel) w ok op

def leftTest : Word 9 → Prop := TriangleStart [8,1,2,3] [8,5,6,7] [3,4,5]
def rightTest : Word 9 → Prop := TriangleStart [7,8,0,1] [7,3,4,5] [1,2,3]

theorem left_via (w : Word 9) (ok : Proper w) (op : leftTest w) :
    Reaches (RimStep.Lift 4 (Reaches (MultiArc.Ready held leftHand))) w :=
  left_outer_via w ok (TriangleStart.forget op)

theorem right_via (w : Word 9) (ok : Proper w) (op : rightTest w) :
    Reaches (RimStep.Lift 2 (Reaches (MultiArc.Ready held rightHand))) w :=
  right_outer_via w ok (TriangleStart.forget op)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
