import MettapediaFourColor.StraightDemandResidual
import MettapediaFourColor.StraightRouteEscape

/-!
# Six short arcs using one routing

These are contacts in a graph. They do not assert independently
chosen Kempe exchanges can be executed simultaneously.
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

def RoutedContacts : Prop :=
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
    Singles.Selection (dual D sph) →
    Singles.SeparatedSupply (dual D sph) →
    (∃ l, Singles.Picks (dual D sph) ∅ l ∧ l.length = 6 ∧
      (Singles.endpoints l).Nodup ∧ (Singles.endpoints l).length = 12) →
    Singles.Reserved (dual D sph) →
    (∃ F l, Singles.Routed (dual D sph) F ∧ Singles.Picks (dual D sph) ∅ l ∧
      Singles.Places (dual D sph) F l ∧ Singles.Different (dual D sph) l ∧
      l.length = 6 ∧ (Singles.endpoints l).Nodup ∧ (Singles.endpoints l).length = 12) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem routed_contacts_iff : ResidualGain ↔ RoutedContacts := by
  rw [demand_contacts_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
      sites loads bounds fixed one count choice requests pairs _ _
    exact step G D sph six size g all geom marks triple joint free cap many due cost sites
      loads bounds fixed one count choice requests pairs
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
    sites loads bounds fixed one count choice requests pairs r U st
  by_contra fail
  have bad : ¬TaitColorable G := fun colour => fail (gain_of_tait g st.narrow colour)
  have erase := erase_single D sph g all
  have system := all_routed D sph g six (.inl erase) bad
  obtain ⟨F,route⟩ := system.all
  obtain ⟨l,pairs'⟩ := system.six route
  exact fail (step G D sph six size g all geom marks triple joint free cap many due cost sites
    loads bounds fixed one count choice requests pairs system ⟨F,l,route,pairs'⟩ r U st)

theorem fourColor_of_routed_contacts (step : RoutedContacts) : FourColorTheorem :=
  fourColor_of_residual (routed_contacts_iff.mpr step)

theorem drawing_of_routed_contacts (step : RoutedContacts)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (routed_contacts_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
