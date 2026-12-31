import MettapediaFourColor.StraightPriceResidual
import MettapediaFourColor.StraightPivotSector

/-!
# Necessary observations for every five, six, five sector

An unresolved map must permit both pivot observations. Each
observation includes a route from the specified opening and an
assignment on the actual exterior shared by the two readings.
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

open Port.Dual.Rolling.FiveSixFive

def FixedPivots {W : Type} [Fintype W] [DecidableEq W] {K : SimpleGraph W}
    [K.LocallyFinite] (R : Data K) : Prop :=
  ∀ ⦃h⦄ ⦃b : Fin 7 → W⦄, RimAt R h b →
    K.degree (b 0) = 5 → K.degree (b 1) = 6 → K.degree (b 2) = 5 →
    let f := centres h b
    let E := erase K (inner f)
    ∃ z, Rows R z f ∧ z 5 = b 3 ∧ z 8 = b 6 ∧
      BlockAt K E z f ∧ BlockAt K E (z ∘ revZ) (f ∘ revF)

theorem pivot_degrees {W : Type} [Fintype W] [DecidableEq W] {K : SimpleGraph W}
    [K.LocallyFinite] {R : Data K} (fixed : FixedPivots R) {h : W} {b : Fin 7 → W}
    (rim : RimAt R h b) (dx : K.degree (b 0) = 5) (dy : K.degree (b 1) = 6)
    (dz : K.degree (b 2) = 5) : 6 ≤ K.degree (b 3) ∧ 6 ≤ K.degree (b 6) := by
  obtain ⟨z,_,a,t,left,right⟩ := fixed rim dx dy dz
  rw [← a,← t]
  exact ⟨left.1,right.1⟩

def FixedContacts : Prop :=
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
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem fixed_contacts_iff : ResidualGain ↔ FixedContacts := by
  rw [priced_contacts_iff]
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
      sites loads bounds _
    exact step G D sph six size g all geom marks triple joint free cap many due cost sites
      loads bounds
  intro step _ _ _ G _ D sph six size g all geom marks triple joint free cap many due cost
    sites loads bounds r U st
  by_contra fail
  let uniq := unique_edges D sph g six.1
  have geo := geometry D sph uniq g six
  have bad : ∀ q, ¬ Vertex.Proper (dual D sph) q :=
    fun q ok => fail (from_colour D sph g st.narrow ok)
  refine fail (step G D sph six size g all geom marks triple joint free cap many due cost sites
    loads bounds ?_ r U st)
  intro h b rim dx dy dz
  exact pivot_sides D sph uniq g geo rim dx dy dz bad all

theorem fourColor_of_fixed_contacts (step : FixedContacts) : FourColorTheorem :=
  fourColor_of_residual (fixed_contacts_iff.mpr step)

theorem drawing_of_fixed_contacts (step : FixedContacts)
    {W : Type*} [Finite W] {K : SimpleGraph W} (d : PlaneDrawing K) : K.Colorable 4 :=
  drawing_of_residual (fixed_contacts_iff.mpr step) d

end
end Sphere
end FourColor.Augment.Local.Straight
