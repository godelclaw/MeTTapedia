import MettapediaFourColor.LocalPortCappedFill

/-!
# Every proper exterior can be brought to a filling
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Capped
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def passes := Ternary.rounds 9 5

set_option maxHeartbeats 1300000 in
theorem verified : Ternary.check 9 (Ternary.sweep 9 fillMask passes) = 0 := by
  decide +kernel

theorem reach (w : Word 10) (ok : Proper w) : Reaches Fill w :=
  Ternary.route (Ternary.sweep_sound passes fill_sound) verified w ok

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Capped
