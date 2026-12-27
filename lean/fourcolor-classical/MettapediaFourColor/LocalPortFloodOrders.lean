import MettapediaFourColor.LocalPortFloodNormalize

/-!
# Checking the order condition for the four short chains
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
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
theorem rim7_strategy : Rim56556.shell.Strategy (third 7) := by
  refine read_marks _ _ ?_ Rim56556.solve
  intro i
  revert i
  unfold Layout.Mark
  simp only [Rim56556.chosen,third,Set.mem_ofPred_eq]
  decide +kernel

theorem rim5_strategy : Rim55555.shell.Strategy (tips 5) := by
  refine read_marks _ _ ?_ Rim55555.solve
  intro i
  revert i
  unfold Layout.Mark
  simp only [Rim55555.chosen,tips,Set.mem_ofPred_eq]
  decide +kernel

theorem rim8_test : ChainTest arcEight (third 8) := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_⟩
  · unfold Layout.Spaced
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Flanks Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel

theorem rim7_test : ChainTest Rim56556.shell (third 7) := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_⟩
  · unfold Layout.Spaced
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Flanks Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel

theorem rim6_test : ChainTest arcSix (tips 6) := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_⟩
  · unfold Layout.Spaced
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Flanks Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel

theorem rim5_test : ChainTest Rim55555.shell (tips 5) := by
  refine ⟨⟨?_,?_,?_,Fin.val,?_⟩,?_,?_⟩
  · unfold Layout.Spaced
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Flanks Near
    simp only [tips,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
