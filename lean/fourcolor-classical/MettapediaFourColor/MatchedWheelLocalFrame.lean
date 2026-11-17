import MettapediaFourColor.MatchedWheelNativeFrame

/-!
# Native wheel bounds allowing an exceptional source hub

Only source vertices outside the contracted hub need the upper degree
bound. The actual quotient labels and remote incidence law transport
these bounds to the normalized native sphere. No all-five/six source
profile or original-source colouring is assumed.
-/
namespace FourColor.MatchedWheelLocalFrame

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

local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation tri q

variable (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := fun _ _ => Classical.propDecidable _

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
local notation "R" => NativeTriangularRealization.rotation F.toForm outer

theorem upper (core : Orbit F.map.node)
    (at_core : MatchedWheelNativeFrame.labels rotation tri P F sphere boundary core = q P.hub)
    (old : ∀ v, v ≠ P.hub → G.degree v ≤ 6) :
    ∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6 := by
  intro v away
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have different : q (F.projection point).val.fst ≠ q P.hub := by
    intro same
    apply away
    apply (MatchedWheelNativeFrame.labels rotation tri P F sphere boundary).injective
    exact (MatchedWheelNativeFrame.label_value rotation tri P F outer sphere boundary point).trans
      (same.trans at_core.symm)
  have oldAway : (F.projection point).val.fst ≠ P.hub := by
    intro same
    exact different (congrArg q same)
  exact (MatchedWheelNativeFrame.projected_upper rotation tri P F outer sphere boundary
    point (F.projection point).val.fst rfl different).trans (old _ oldAway)

theorem frame (oldUpper : ∀ v, v ≠ P.hub → G.degree v ≤ 6)
    (oldRemote : ∀ v, v ≠ P.hub → ¬ G.Adj P.hub v → 5 ≤ G.degree v)
    (core : Orbit F.map.node)
    (at_core : MatchedWheelNativeFrame.labels rotation tri P F sphere boundary core = q P.hub) :
    (∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6) ∧
    (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
      5 ≤ EulerianSphere.degree R v) := by
  refine ⟨upper rotation tri P F outer sphere boundary core at_core oldUpper,?_⟩
  intro v away remote
  obtain ⟨different,far⟩ := MatchedWheelNativeFrame.remote_image rotation tri P F
    outer sphere boundary core v at_core away remote
  rw [MatchedWheelNativeFrame.remote_exact rotation tri P F outer sphere boundary core v
    at_core away remote]
  exact CoreWheelRemote.remote_minimum P (fun u away far => by
    convert oldRemote u away far using 1
    · exact SimpleGraph.degree_instance_independent _ _ _) _ different far

end
end FourColor.MatchedWheelLocalFrame
