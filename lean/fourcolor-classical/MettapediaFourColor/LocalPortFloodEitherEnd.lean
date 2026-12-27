import MettapediaFourColor.LocalPortFloodAlternatingPlay

/-!
# Either end of the pentagon can face the exceptional vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


theorem play566656 : rim566656.Strategy ends566656 := by
  refine Rebase.strategy (t := 2) (s := 3) ?_ ?_ play565666
  · unfold Rebase Layout.Joined
    decide +kernel
  simp only [ends565666,ends566656,Set.mem_ofPred_eq]
  decide +kernel

theorem pins565556 : PinsFirst rim565556 := by
  apply FromZero.both (anchor565556 play565556) (anchor565556 play565556)
  · unfold Mirror Layout.Joined
    decide +kernel
  · unfold Mirror Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

theorem pins565566 : PinsFirst rim565566 := by
  apply FromZero.both (anchor565566 play565566) (anchor566556 play566556)
  · unfold Mirror Layout.Joined
    decide +kernel
  · unfold Mirror Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

theorem pins565656 : PinsFirst rim565656 := by
  apply FromZero.both (anchor565656 play565656) (anchor565656 play565656)
  · unfold Mirror Layout.Joined
    decide +kernel
  · unfold Mirror Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

theorem pins565666 : PinsFirst rim565666 := by
  apply FromZero.both (anchor565666 play565666) (anchor566656 play566656)
  · unfold Mirror Layout.Joined
    decide +kernel
  · unfold Mirror Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

theorem pins566556 : PinsFirst rim566556 := by
  apply FromZero.both (anchor566556 play566556) (anchor565566 play565566)
  · unfold Mirror Layout.Joined
    decide +kernel
  · unfold Mirror Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

theorem pins566656 : PinsFirst rim566656 := by
  apply FromZero.both (anchor566656 play566656) (anchor565666 play565666)
  · unfold Mirror Layout.Joined
    decide +kernel
  · unfold Mirror Layout.Joined
    decide +kernel
  unfold Layout.Joined
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
