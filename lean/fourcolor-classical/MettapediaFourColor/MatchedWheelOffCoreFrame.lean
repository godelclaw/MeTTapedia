import MettapediaFourColor.MatchedWheelNativeFrame

/-!
# Matched-wheel degree bounds with an exceptional source core

Every noncore quotient vertex has a singleton original representative,
distinct from the contracted hub. Its degree bound therefore needs only
off-core source bounds. Remote vertices retain their original degrees.
The contracted hub itself may have arbitrarily large source degree.
-/
namespace FourColor.MatchedWheelOffCoreFrame
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)
  (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)

local notation "q" => CoreWheelRemote.quotient P
local notation "R" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" => MatchedWheelNativeFrame.labels rotation tri P F sphere boundary

theorem upper (core : Orbit F.map.node) (atCore : L core = q P.hub)
    (old : ∀ u, u ≠ P.hub → G.degree u ≤ 6) :
    ∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6 := by
  intro v away
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have different : q (F.projection point).val.fst ≠ q P.hub := by
    intro same
    apply away
    apply (L).injective
    exact (MatchedWheelNativeFrame.label_value rotation tri P F outer sphere boundary point).trans
      (same.trans atCore.symm)
  have notHub : (F.projection point).val.fst ≠ P.hub := fun same =>
    different (congrArg q same)
  exact (MatchedWheelNativeFrame.projected_upper rotation tri P F outer sphere boundary
    point (F.projection point).val.fst rfl different).trans (old _ notHub)

theorem remote_minimum (core : Orbit F.map.node) (atCore : L core = q P.hub)
    (old : ∀ u, u ≠ P.hub → 5 ≤ G.degree u) :
    ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
      5 ≤ EulerianSphere.degree R v := by
  have source := CoreWheelRemote.remote_minimum P (fun u different _ => by
    exact (old u different).trans_eq (G.degree_instance_independent u _ _))
  intro v away remote
  obtain ⟨different,far⟩ := MatchedWheelNativeFrame.remote_image rotation tri P F
    outer sphere boundary core v atCore away remote
  rw [MatchedWheelNativeFrame.remote_exact rotation tri P F outer sphere boundary
    core v atCore away remote]
  exact source _ different far

end
end FourColor.MatchedWheelOffCoreFrame
