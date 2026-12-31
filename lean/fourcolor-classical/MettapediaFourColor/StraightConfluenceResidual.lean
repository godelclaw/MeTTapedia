import MettapediaFourColor.StraightMobileResidual
import MettapediaFourColor.StraightConfluenceOrder

/-!
# Residual improvement at terminal pentagons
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

open Surround.Pay.Singles Port.Dual.Rolling.Confluence

def TerminalContacts : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    TwoFree (dual D sph) →
    480 ≤ Angle.capacity (dual D sph) (LargeFaces (dual D sph)) →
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
    46080 ≤ Rebate.capacity (dual D sph) (LargeFaces (dual D sph)) →
    15 ≤ (LargeFaces (dual D sph)).card →
    Singles.Flower.Mobile (dual D sph) →
    (∀ C : Finset (Face D), C.Nonempty → Tested (dual D sph) C →
      ∃ x ∈ C, ∀ y ∈ C, ¬ Feeds (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) x y) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem terminal_contacts_iff : ResidualGain ↔ TerminalContacts := by
  rw [mobile_contacts_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap due cost
      sites loads bounds fixed one count choice requests pairs route arcs bill many net _
    exact step G D sph six size g all geom marks triple joint free cap due cost sites
      loads bounds fixed one count choice requests pairs route arcs bill many net
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap due cost
    sites loads bounds fixed one count choice requests pairs route arcs bill many net r U st
  by_contra fail
  have sink (C : Finset (Face D)) (ne : C.Nonempty) (low : Tested (dual D sph) C) :=
    confluence_sink D sph (unique_edges D sph g six.1) g
      (geometry D sph _ g six) all st.narrow fail ne low
  exact fail (step G D sph six size g all geom marks triple joint free cap due cost sites
    loads bounds fixed one count choice requests pairs route arcs bill many net sink r U st)

theorem fourColor_of_terminal_contacts (step : TerminalContacts) : FourColorTheorem :=
  fourColor_of_residual (terminal_contacts_iff.mpr step)

theorem drawing_of_terminal_contacts (step : TerminalContacts)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (terminal_contacts_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
