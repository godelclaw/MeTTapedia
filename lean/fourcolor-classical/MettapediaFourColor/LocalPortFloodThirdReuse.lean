import MettapediaFourColor.LocalPortFloodThirdRims

/-!
# Shift an existing pentagonal play to the far seam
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


theorem third56655 : Tie rim56655 ends56655 := by
  refine ⟨?_,?_,⟨Fin.val,?_⟩,?_,?_,?_⟩
  case refine_6 =>
    apply Rebase.play (t := 2) (s := 2) _ _ chain55566.play
    · unfold Rebase Layout.Joined
      decide +kernel
    · simp only [tie55566,ends56655,Set.mem_ofPred_eq]
      decide +kernel
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends56655,Set.mem_ofPred_eq]
    decide +kernel

theorem third56656 : Tie rim56656 ends56656 := by
  refine ⟨?_,?_,⟨Fin.val,?_⟩,?_,?_,?_⟩
  case refine_6 =>
    apply Rebase.play (t := 2) (s := 3) _ _ chain56566.play
    · unfold Rebase Layout.Joined
      decide +kernel
    · simp only [tie56566,ends56656,Set.mem_ofPred_eq]
      decide +kernel
  all_goals
    simp only [Layout.Spaced,First,Twin,Layout.Joined,Near,Order,Forward,Flanks,
      ends56656,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
