import MettapediaFourColor.LocalPortFloodFarGain

/-!
# Open seam orders for one and three consecutive pentagons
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

theorem three_run_strategy : Rim55566.shell.Strategy (third 7) := by
  refine read_marks _ _ ?_ Rim55566.solve
  intro i
  revert i
  unfold Layout.Mark
  simp only [Rim55566.chosen,third,Set.mem_ofPred_eq]
  decide +kernel

theorem one_run_strategy : Rim56666.shell.Strategy {i | oneRun i} := by
  refine read_marks _ _ ?_ Rim56666.solve
  intro i
  revert i
  unfold Layout.Mark
  simp only [Rim56666.chosen,oneRun,Set.mem_ofPred_eq]
  decide +kernel

theorem three_run_test : ChainTest Rim55566.shell (third 7) := by
  refine ⟨⟨?_,?_,?_,(fun i => if i = 0 then 7 else i.val),?_⟩,?_,?_⟩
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


theorem one_run_test : ChainTest Rim56666.shell {i | oneRun i} := by
  refine ⟨⟨?_,?_,?_,(fun i => if i = 0 then 9 else i.val),?_⟩,?_,?_⟩
  · unfold Layout.Spaced
    simp only [oneRun,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Touches Near
    simp only [oneRun,Set.mem_ofPred_eq]
    decide +kernel
  · unfold First Twin Layout.Joined Near
    simp only [oneRun,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Order Forward Near
    simp only [oneRun,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Twin Layout.Joined
    simp only [oneRun,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Flanks Near
    simp only [oneRun,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
