import MettapediaFourColor.LocalPortFloodThirdPlay

/-!
# Shared anchors from the earlier six-petal plays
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


theorem third566556 : Tie rim566556 ends566556 := by
  refine OptionAt.tie ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play566556⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends566556,Set.mem_ofPred_eq]
    decide +kernel

theorem third566565 : Tie rim566565 ends566565 := by
  refine OptionAt.tie ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play566565⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends566565,Set.mem_ofPred_eq]
    decide +kernel

theorem third566656 : Tie rim566656 ends566656 := by
  refine OptionAt.tie ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play566656⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends566656,Set.mem_ofPred_eq]
    decide +kernel

theorem third566665 : Tie rim566665 ends566665 := by
  refine OptionAt.tie ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play566665⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends566665,Set.mem_ofPred_eq]
    decide +kernel

theorem third_hex : Tie hex east := by
  refine OptionAt.tie ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,hex_east⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      east,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
