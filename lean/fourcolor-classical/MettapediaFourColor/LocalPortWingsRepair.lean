import MettapediaFourColor.LocalPortWings

/-!
# Exchanges for the two wings
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open Ternary

set_option maxRecDepth 8192 in
theorem complete : Ternary.check 9 (Ternary.sweep 9 joined (rounds 9 5)) = 0 := by
  decide +kernel

theorem repair (w : Rim) (p : Proper w) : Reaches Ready w :=
  Ternary.route (sweep_sound (rounds 9 5) joined_sound) complete w p

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
