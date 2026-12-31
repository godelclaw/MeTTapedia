import MettapediaFourColor.StraightPivotResidual
import MettapediaFourColor.StraightSoleEscape

/-!
# The pentagons left after cancelling private contacts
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


open Surround Pay Pay.Angle.Isolated

def SoleContacts : Prop :=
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
    432 ≤ Excess.excess (dual D sph) →
    6 ≤ (Excess.centres (dual D sph)).card →
    Loads (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) (mass (dual D sph)) →
    SectorBounds (Port.Height.Flood.turn D sph (unique_edges D sph g six.1))
      (mass (dual D sph)) →
    FixedPivots (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    Singles.Unique (dual D sph) →
    (Singles.remainder (dual D sph)).card = 12 + Singles.total (dual D sph) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem sole_contacts_iff : ResidualGain ↔ SoleContacts := by
  rw [fixed_contacts_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
      sites loads bounds fixed _ _
    exact step G D sph six size g all geom marks triple joint free cap many due cost sites
      loads bounds fixed
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
    sites loads bounds fixed r U st
  by_contra fail
  have bad : ¬TaitColorable G := fun colour => fail (gain_of_tait g st.narrow colour)
  have erase := erase_single D sph g all
  have one := private_spacing D sph g six (.inl erase) bad
  exact fail (step G D sph six size g all geom marks triple joint free cap many due cost sites
    loads bounds fixed one (Singles.remainder_eq one (direction_balance D sph g six)) r U st)

theorem fourColor_of_sole_contacts (step : SoleContacts) : FourColorTheorem :=
  fourColor_of_residual (sole_contacts_iff.mpr step)

theorem drawing_of_sole_contacts (step : SoleContacts)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (sole_contacts_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
