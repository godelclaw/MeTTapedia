import MettapediaFourColor.TwoTipRepeatedExtraDisks
import MettapediaFourColor.FourCycleNativeDegreeSum

/-!
# Native degree bounds on both actual repeated-extra shores

The source supplies the cut, not a successful colouring. Every boundary
vertex except the ten-valent hub has degree between three and five on
each disk. In particular the shared extra vertex cannot become two-valent
or exceed five on either side. The hub and filled-cap parity budgets are
separate obligations.
-/
namespace FourColor.TwoTipRepeatedExtraDegrees

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)
  (shared : TwoTipRepeatedExtraCut.extra N = TwoTipRepeatedExtraCut.otherExtra N)
  (positive : 1 ≤ N.k) (proper : N.k ≤ 3)

local notation "C" => TwoTipRepeatedExtraShores.cycle N shared positive proper

theorem boundary_bounds (side : OrbitFace N.rotation.toRotationSystem → Prop)
    (cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FourCycleNativeDisk.cut (TwoTipRepeatedExtraShores.cycle N shared positive proper)))
    (i : Fin 4) (offHub : i ≠ 0) :
    3 ≤ degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
        (FourCycleNativePorts.port N.rotation (C) side cut i) ∧
      degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
        (FourCycleNativePorts.port N.rotation (C) side cut i) ≤ 5 := by
  have away : (C) i ≠ N.d.fst := by
    change (C) i ≠ (C) 0
    exact fun same => offHub ((C).injective same)
  have sourceUpper : G.degree ((C) i) ≤ 6 := by
    rcases N.profile ((C) i) away with five | six
    · have exactDegree : G.degree ((C) i) = 5 :=
        (G.degree_instance_independent _ _ _).trans five
      omega
    · have exactDegree : G.degree ((C) i) = 6 :=
        (G.degree_instance_independent _ _ _).trans six
      omega
  have upper := FourCycleNativeDegreeSum.upper N.rotation (C) side cut N.sphere i 6 sourceUpper
  exact ⟨FourCycleNativeDegreeSum.minimum N.rotation (C) side cut N.sphere i,by omega⟩

theorem supplied :
    ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
    ∃ cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FourCycleNativeDisk.cut (C)),
    ∃ reverse : NativeFaceSideRotation.Cut N.rotation.toRotationSystem (fun f => ¬ side f)
      (FourCycleNativeDisk.cut (C)),
    ∀ i : Fin 4, i ≠ 0 →
      (3 ≤ degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
          (FourCycleNativePorts.port N.rotation (C) side cut i) ∧
        degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
          (FourCycleNativePorts.port N.rotation (C) side cut i) ≤ 5) ∧
      (3 ≤ degree (FourCycleNativeDisk.raw N.rotation (C) (fun f => ¬ side f) reverse)
          (FourCycleNativePorts.port N.rotation (C) (fun f => ¬ side f) reverse i) ∧
        degree (FourCycleNativeDisk.raw N.rotation (C) (fun f => ¬ side f) reverse)
          (FourCycleNativePorts.port N.rotation (C) (fun f => ¬ side f) reverse i) ≤ 5) := by
  obtain ⟨side,cut,reverse,_left,_right,_leftSize,_rightSize⟩ :=
    TwoTipRepeatedExtraDisks.supplied N shared positive proper
  exact ⟨side,cut,reverse,fun i offHub =>
    ⟨boundary_bounds N shared positive proper side cut i offHub,
      boundary_bounds N shared positive proper _ reverse i offHub⟩⟩

end
end FourColor.TwoTipRepeatedExtraDegrees
