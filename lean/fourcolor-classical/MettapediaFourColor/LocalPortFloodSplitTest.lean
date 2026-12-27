import MettapediaFourColor.LocalPortFloodSplit

/-!
# Supplying the four seams facing the opposite pentagons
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
open FourColor.Augment.Local.Port.Wheel.Partition.Rim566566 (shell)
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
theorem split_test : Test shell splitEnds := by
  constructor
  · unfold Layout.Spaced
    simp only [splitEnds,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [splitEnds,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [splitEnds,Set.mem_ofPred_eq]
    decide +kernel
  · refine ⟨Fin.val,?_⟩
    unfold Order Forward Near
    simp only [splitEnds,Set.mem_ofPred_eq]
    decide +kernel

theorem split_pins : ∀ i ∈ splitEnds, Twin shell i := by
  unfold Twin Layout.Joined
  simp only [splitEnds,Set.mem_ofPred_eq]
  decide +kernel

theorem split_flanks : Flanks (· ∈ splitEnds) := by
  unfold Flanks Near
  simp only [splitEnds,Set.mem_ofPred_eq]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
