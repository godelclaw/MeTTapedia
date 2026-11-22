import MettapediaFourColor.FourCycleOppositeSpokes
import MettapediaFourColor.TwoTipRepeatedExtraDegrees

/-!
# Both retained six tips have actual degree four on either repeated-extra shore

The source star places the hub and shared extra at positions one and four.
These are opposite in the six-star, so the geometric cut leaves four actual
darts on each side. No balance of the two hub arcs is required.
-/
namespace FourColor.TwoTipShoreTipDegrees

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

variable (side : OrbitFace N.rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
    (FourCycleNativeDisk.cut (TwoTipRepeatedExtraShores.cycle N shared positive proper)))

theorem first_tip : degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
    (FourCycleNativePorts.port N.rotation (C) side cut 1) = 4 := by
  have arity : G.degree N.d.fst = 5 + 5 :=
    (G.degree_instance_independent _ _ _).trans N.arity
  let base := EvenWheelBoundaryReading.base N.rotation N.d (n := 5) N.sphere.cyclic arity
    (TwoTipFourRecognition.triangular N) (0 : Fin 10)
  have six : G.degree base.fst = 6 :=
    (G.degree_instance_independent _ _ _).trans N.first_six
  have one : (GraphFaceSideSpokes.spoke N.rotation base (1 : Fin 6)).snd = N.d.fst :=
    FiveRimAnnulus.one N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) 0
  apply FourCycleOppositeSpokes.degree_four N.rotation N.sphere.cyclic (C) base six 1 rfl
  exact Or.inl ⟨one,rfl⟩

theorem second_tip : degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
    (FourCycleNativePorts.port N.rotation (C) side cut 3) = 4 := by
  have arity : G.degree N.d.fst = 5 + 5 :=
    (G.degree_instance_independent _ _ _).trans N.arity
  let base := EvenWheelBoundaryReading.base N.rotation N.d (n := 5) N.sphere.cyclic arity
    (TwoTipFourRecognition.triangular N) (TwoTipFourIndices.tip N.k N.bound)
  have six : G.degree base.fst = 6 :=
    (G.degree_instance_independent _ _ _).trans N.second_six
  have one : (GraphFaceSideSpokes.spoke N.rotation base (1 : Fin 6)).snd = N.d.fst :=
    FiveRimAnnulus.one N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) (TwoTipFourIndices.tip N.k N.bound)
  apply FourCycleOppositeSpokes.degree_four N.rotation N.sphere.cyclic (C) base six 3 rfl
  exact Or.inr ⟨one,shared.symm⟩

end
end FourColor.TwoTipShoreTipDegrees
