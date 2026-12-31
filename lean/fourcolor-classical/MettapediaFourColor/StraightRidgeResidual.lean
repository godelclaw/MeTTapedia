import MettapediaFourColor.StraightTouchingResidual
import MettapediaFourColor.StraightRidgeEscape

/-!
# An actual five–high–high path in the remaining triangulation
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open Surround Pay

def RidgeContacts : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    TwoFree (dual D sph) →
    480 ≤ Angle.capacity (dual D sph) (LargeFaces (dual D sph)) →
    13 ≤ (LargeFaces (dual D sph)).card →
    12 ≤ Incidence.outstanding (dual D sph) →
    (∃ a b p, 7 ≤ (dual D sph).degree a ∧ (dual D sph).Adj a b ∧ 7 ≤ (dual D sph).degree b ∧
      (dual D sph).Adj a p ∧ (dual D sph).degree p = 5) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem ridge_contacts_iff : ResidualGain ↔ RidgeContacts := by
  rw [touching_stars_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due
    rintro ⟨a,b,p,ha,e,hb,_,_⟩
    exact step G D sph six size g all geom marks triple joint free cap many due ⟨a,b,ha,e,hb⟩
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due _ r U state
  by_cases h : Pay.Angle.Isolated.Ridge.Quiet (dual D sph)
  · exact quiet_gain D sph g six all state.narrow h
  apply step G D sph six size g all geom marks triple joint free cap many due _ r U state
  unfold Pay.Angle.Isolated.Ridge.Quiet at h
  push Not at h
  obtain ⟨a,ha,b,e,hb,p,i,hp⟩ := h
  exact ⟨a,b,p,ha,e,hb,i,hp⟩

theorem fourColor_of_ridge_contacts (step : RidgeContacts) : FourColorTheorem :=
  fourColor_of_residual (ridge_contacts_iff.mpr step)

theorem drawing_of_ridge_contacts (step : RidgeContacts)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (ridge_contacts_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
