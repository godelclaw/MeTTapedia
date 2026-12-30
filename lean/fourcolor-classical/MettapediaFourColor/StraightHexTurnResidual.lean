import MettapediaFourColor.StraightHexTurnTiled
import MettapediaFourColor.StraightPolePersistRemaining
import MettapediaFourColor.LocalReference

/-!
# The residual after charging all disjoint pentagon triples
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


/-- Every possible choice of marked pentagon triples must leave
at least two triangles free of marks. No enumeration is assumed. -/
def UntiledRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    TwoFree (dual D sph) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem untiled_iff : PersistRemaining ↔ UntiledRemaining := by
  constructor
  · intro step _ _ _ G _ D sph six size g all geom marks triple joint _
    exact step G D sph six size g all geom marks triple joint
  intro step _ _ _ G _ D sph six size g all geom marks triple joint r U state
  by_contra fail
  exact fail (step G D sph six size g all geom marks triple joint
    (two_free_of_fail D sph g six state.narrow fail) r U state)

theorem onePair_of_untiled (h : UntiledRemaining) : OnePair :=
  onePair_of_persistence (untiled_iff.mpr h)

theorem fourColor_of_untiled (h : UntiledRemaining) : FourColorTheorem :=
  fourColor_of_onePair (onePair_of_untiled h)

theorem drawing_of_untiled (h : UntiledRemaining) {W : Type*} [Finite W] {K : SimpleGraph W}
    (d : PlaneDrawing K) : K.Colorable 4 :=
  d.colorable (fourColor_of_untiled h)

end
end Sphere
end FourColor.Augment.Local.Straight
