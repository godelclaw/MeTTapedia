import MettapediaFourColor.LocalPortFloodCrossMarks

/-!
# Two plays for every pattern with separated pentagonal petals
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


theorem usable565656 : OptionAt rim565656 ends565656 := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play565656⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends565656,Set.mem_ofPred_eq]
    decide +kernel

theorem usable565666 : OptionAt rim565666 ends565666 := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play565666⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends565666,Set.mem_ofPred_eq]
    decide +kernel

theorem usable566656 : OptionAt rim566656 ends566656 := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_,play566656⟩
  all_goals
    simp only [Layout.Spaced,Touches,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends566656,Set.mem_ofPred_eq]
    decide +kernel

theorem two565656 : TwoPlays rim565656 := by
  refine ⟨?_,_,_,usable565656,usable565656.mirror ?_ ?_,?_⟩
  all_goals
    simp only [EdgeOnly,Near,Mirror,Layout.Joined,CrossMarks,flipSet,
      ends565656,Set.mem_ofPred_eq]
    decide +kernel

theorem two565666 : TwoPlays rim565666 := by
  refine ⟨?_,_,_,usable565666,usable566656.mirror ?_ ?_,?_⟩
  all_goals
    simp only [EdgeOnly,Near,Mirror,Layout.Joined,CrossMarks,flipSet,
      ends565666,ends566656,Set.mem_ofPred_eq]
    decide +kernel

theorem two566656 : TwoPlays rim566656 := by
  refine ⟨?_,_,_,usable566656,usable565666.mirror ?_ ?_,?_⟩
  all_goals
    simp only [EdgeOnly,Near,Mirror,Layout.Joined,CrossMarks,flipSet,
      ends566656,ends565666,Set.mem_ofPred_eq]
    decide +kernel

theorem two566566 : TwoPlays Partition.Rim566566.shell := by
  have t : OptionAt Partition.Rim566566.shell splitEnds :=
    ⟨split_test,split_pins,split_flanks,split_strategy⟩
  refine ⟨?_,_,_,t,t.reverse ?_,?_⟩
  all_goals
    simp only [EdgeOnly,Near,Flip,Layout.Joined,CrossMarks,flipSet,splitEnds,Set.mem_ofPred_eq]
    decide +kernel

theorem two566666 : TwoPlays hex := by
  have t : OptionAt hex east := by
    refine ⟨east_test,?_,?_,hex_east⟩
    all_goals
      simp only [Twin,Layout.Joined,Near,Flanks,east,Set.mem_ofPred_eq]
      decide +kernel
  refine ⟨?_,_,_,t,t.reverse ?_,?_⟩
  all_goals
    simp only [EdgeOnly,Near,Flip,Layout.Joined,CrossMarks,flipSet,east,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
