import MettapediaFourColor.StraightRidgeResidual
import MettapediaFourColor.StraightExcessEscape

/-!
# Many distinct pentagonal contacts on high edges of the residual map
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

def ExcessContacts : Prop :=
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
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem excess_contacts_iff : ResidualGain ↔ ExcessContacts := by
  rw [ridge_contacts_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due _ sites
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) sites)
    obtain ⟨b,p,h⟩ := Excess.centre_contact ha
    exact step G D sph six size g all geom marks triple joint free cap many due ⟨a,b,p,h⟩
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due _ r U state
  by_cases high : 432 ≤ Excess.excess (dual D sph)
  · exact step G D sph six size g all geom marks triple joint free cap many due high
      (Excess.six_centres high) r U state
  exact excess_gain D sph g six all state.narrow (Nat.lt_of_not_ge high)

theorem fourColor_of_excess_contacts (step : ExcessContacts) : FourColorTheorem :=
  fourColor_of_residual (excess_contacts_iff.mpr step)

theorem drawing_of_excess_contacts (step : ExcessContacts)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (excess_contacts_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
