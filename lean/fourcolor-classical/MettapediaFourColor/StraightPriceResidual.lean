import MettapediaFourColor.StraightFiveSixFive
import MettapediaFourColor.StraightExcessResidual

/-!
# A common population for all sectors in the residual problem

Every comparison is made in the original dual graph. A different
start can be used for each edge without changing the population.
At a seven with a five, six, five sector each end has a strictly
larger alternative, on its own side of the remaining four spokes.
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

def SectorBounds {W : Type} {K : SimpleGraph W} [K.LocallyFinite] (R : Data K)
    (X : W → W → ℤ) : Prop :=
  ∀ ⦃h⦄ ⦃b : Fin 7 → W⦄, RimAt R h b →
    K.degree (b 0) = 5 → K.degree (b 1) = 6 → K.degree (b 2) = 5 →
    9 * X h (b 0) ≤ 4 * (X h (b 3) + X h (b 4)) ∧
    9 * X h (b 2) ≤ 4 * (X h (b 6) + X h (b 5))

theorem sector_bounds {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
    (g : Geometry G) (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (fail : ¬∃ q, Better G r q) :
    SectorBounds (Port.Height.Flood.turn D sph uniq) (mass (dual D sph)) := by
  intro h b rim dx dy dz
  have bad : ∀ q, True → ¬Vertex.Proper (dual D sph) q :=
    fun q _ ok => fail (from_colour D sph g state ok)
  simpa only [count_all] using sector_prices D sph uniq g geo rim dx dy dz
    (P := fun _ => True) ⟨.all _,bad⟩

theorem sector_exits {W : Type} {K : SimpleGraph W} [K.LocallyFinite]
    {R : Data K} {X : W → W → ℤ}
    (loads : Loads R X) (bounds : SectorBounds R X)
    {h : W} {b : Fin 7 → W} (rim : RimAt R h b)
    (dx : K.degree (b 0) = 5) (dy : K.degree (b 1) = 6) (dz : K.degree (b 2) = 5) :
    (X h (b 0) < X h (b 3) ∨ X h (b 0) < X h (b 4)) ∧
    (X h (b 2) < X h (b 6) ∨ X h (b 2) < X h (b 5)) := by
  obtain ⟨m,n⟩ := bounds rim dx dy dz
  have l := loads.pos (rim.spoke 0)
  have r := loads.pos (rim.spoke 2)
  omega

def PricedContacts : Prop :=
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
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem priced_contacts_iff : ResidualGain ↔ PricedContacts := by
  rw [excess_contacts_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
      sites _ _
    exact step G D sph six size g all geom marks triple joint free cap many due cost sites
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
    sites r U st
  by_contra fail
  let uniq := unique_edges D sph g six.1
  have geo := geometry D sph uniq g six
  exact fail (step G D sph six size g all geom marks triple joint free cap many due cost sites
    (opening_loads D sph uniq g geo all st.narrow fail)
    (sector_bounds D sph uniq g geo st.narrow fail) r U st)

theorem fourColor_of_priced_contacts (step : PricedContacts) : FourColorTheorem :=
  fourColor_of_residual (priced_contacts_iff.mpr step)

theorem drawing_of_priced_contacts (step : PricedContacts)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (priced_contacts_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
