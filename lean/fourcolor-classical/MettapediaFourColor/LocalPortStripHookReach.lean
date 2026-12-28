import MettapediaFourColor.LocalPortStripHook

/-!
# All exterior words of the turning five-triangle strip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def passes := Ternary.rounds 10 5

set_option maxHeartbeats 3200000 in
theorem verified : Ternary.check 10 (Ternary.sweep 10 fillMask passes) = 0 := by
  decide +kernel

theorem reach (w : Word 11) (ok : Proper w) : Reaches Fill w :=
  Ternary.route (Ternary.sweep_sound passes fill_sound) verified w ok

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
