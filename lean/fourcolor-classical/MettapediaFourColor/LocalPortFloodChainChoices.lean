import MettapediaFourColor.LocalPortFloodTiePlay55666

/-!
# Five more choices of open chains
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


def lastChain : Set (Fin 8) := {i | i = 3 ∨ i = 5 ∨ i = 7}

theorem last_accepts : Accepts arcEight lastChain := by
  apply Rebase.play (t := 1) (s := 1) _ _ accept55666
  · unfold Rebase Layout.Joined
    decide +kernel
  simp only [tie55666,lastChain,Set.mem_ofPred_eq]
  decide +kernel

theorem chain55556 : Tie arcSix tie55556 := by
  refine ⟨?_,?_,⟨Fin.val,?_⟩,?_,?_,accept55556⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      tie55556,Set.mem_ofPred_eq]
    decide +kernel

theorem chain55566 : Tie Rim55566.shell tie55566 := by
  refine ⟨?_,?_,⟨fun i => if i = 0 then 7 else i.val,?_⟩,?_,?_,accept55566⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      tie55566,Set.mem_ofPred_eq]
    decide +kernel

theorem chain55666 : Tie arcEight lastChain := by
  refine ⟨?_,?_,⟨Fin.val,?_⟩,?_,?_,last_accepts⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      lastChain,Set.mem_ofPred_eq]
    decide +kernel

theorem chain56556 : Tie Rim56556.shell tie56556 := by
  refine ⟨?_,?_,⟨Fin.val,?_⟩,?_,?_,accept56556⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      tie56556,Set.mem_ofPred_eq]
    decide +kernel

theorem chain56566 : Tie Rim56566.shell tie56566 := by
  refine ⟨?_,?_,⟨Fin.val,?_⟩,?_,?_,accept56566⟩
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      tie56566,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
