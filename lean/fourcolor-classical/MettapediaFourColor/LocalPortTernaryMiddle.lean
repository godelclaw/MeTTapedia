import MettapediaFourColor.LocalPortTernaryTriangleRoute

/-!
# The triangle at a remote seam needs no prescribed colour at the visible tip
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

def outerStart : Word 10 → Prop :=
  TriangleStart [2,3,4] [6,7,8] [4,5,6]

set_option maxRecDepth 32768
set_option Elab.async false

theorem outer_via (w : Word 10) (ok : Proper w) (op : outerStart w) :
    Reaches (RimStep.Lift 5 (Reaches (Arc.Ready runFive))) w :=
  triangle_route (sweep_sound (rounds 9 8)
    (moved_sound (j := 5) (by decide) (by decide) (exposed_sound runFive)))
    (l := [2,3,4]) (r := [6,7,8]) (s := [4,5,6]) (by decide +kernel) w ok op

omit [NeZero k] in
theorem TriangleStart.forget {l r s : List (Fin (k+1))} {w : Word (k+1)}
    {t : Fin (k+1)} (ok : TriangleStart (t :: l) (t :: r) s w) :
    TriangleStart l r s w := by
  obtain ⟨a,b,c,ab,ca,cb,hl,hr,hs⟩ := ok
  exact ⟨a,b,c,ab,ca,cb,fun i h => hl i (List.mem_cons_of_mem _ h),
    fun i h => hr i (List.mem_cons_of_mem _ h),hs⟩

def opening : Word 10 → Prop :=
  TriangleStart [0,2,3,4] [0,6,7,8] [4,5,6]

theorem middle_via (w : Word 10) (ok : Proper w) (op : opening w) :
    Reaches (RimStep.Lift 5 (Reaches (Arc.Ready runFive))) w :=
  outer_via w ok (TriangleStart.forget op)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
