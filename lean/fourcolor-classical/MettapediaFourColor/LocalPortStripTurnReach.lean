import MettapediaFourColor.LocalPortStripTurn

/-!
# All exterior words of the six-triangle strip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def passes := Ternary.rounds 11 7

set_option maxHeartbeats 3200000 in
theorem verified : Ternary.check 11 (Ternary.sweep 11 fillMask passes) = 0 := by
  decide +kernel

theorem reach (w : Word 12) (ok : Proper w) : Reaches Fill w :=
  Ternary.route (Ternary.sweep_sound passes fill_sound) verified w ok

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
