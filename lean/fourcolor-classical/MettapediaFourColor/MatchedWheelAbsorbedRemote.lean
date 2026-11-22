import MettapediaFourColor.MatchedWheelOffCoreFrame

/-!
# A contracted matched wheel may absorb the low remote exception

The lower degree bound is needed only outside the actual contracted
cluster. Its hub fibre includes every selected hat, so a selected low
outer vertex cannot become a remote vertex of the quotient. Actual
remote degrees are unchanged, including in the native facial normal form.
-/
namespace FourColor.MatchedWheelAbsorbedRemote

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
  (P : MatchedWheelOccurrence.Data G)

local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj :=
  fun _ _ => Classical.propDecidable _

omit [DecidableEq V] [DecidableRel G.Adj] in
include P in
theorem quotient_minimum (lower : ∀ v, v ∉ P.cluster → 5 ≤ G.degree v) :
    ∀ w, w ≠ CoreWheelRemote.quotient P P.hub →
      ¬ (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P P.hub) w →
        5 ≤ (CoreWheelRemote.graph P).degree w := by
  classical
  intro w away remote
  obtain ⟨v,rfl⟩ := JointWheelQuotient.quotient_surjective
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) w
  have outside : v ∉ P.cluster := by
    intro member
    exact away ((JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () v).mpr member)
  rw [CoreWheelRemote.degree P away remote]
  convert lower v outside using 1
  exact G.degree_instance_independent _ _ _

variable (rotation : Data G) (tri : Triangular rotation)
  (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)

local notation "R" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" => MatchedWheelNativeFrame.labels rotation tri P F sphere boundary

theorem native_minimum (core : Orbit F.map.node)
    (atCore : L core = CoreWheelRemote.quotient P P.hub)
    (lower : ∀ v, v ∉ P.cluster → 5 ≤ G.degree v) :
    ∀ v, v ≠ core → ¬ (rotationPrimalGraph (R)).Adj core v →
      5 ≤ EulerianSphere.degree (R) v := by
  have source := quotient_minimum P (fun v outside =>
    (lower v outside).trans_eq (G.degree_instance_independent v _ _))
  intro v away remote
  obtain ⟨different,far⟩ := MatchedWheelNativeFrame.remote_image rotation tri P F
    outer sphere boundary core v atCore away remote
  rw [MatchedWheelNativeFrame.remote_exact rotation tri P F outer sphere boundary
    core v atCore away remote]
  exact source _ different far

end
end FourColor.MatchedWheelAbsorbedRemote
