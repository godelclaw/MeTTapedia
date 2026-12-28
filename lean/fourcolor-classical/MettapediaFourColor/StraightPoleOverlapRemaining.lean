import MettapediaFourColor.StraightPoleOverlapGain
import MettapediaFourColor.StraightPoleContourRemaining
import MettapediaFourColor.LocalPortOddRimAdaptive

/-!
# The residual with simultaneous geometric constraints
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


def OverlapRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem overlap_iff : ResidualGain ↔ OverlapRemaining := by
  constructor
  · intro step _ _ _ G _ D sph six size g all _ _ _
    exact step G D sph six size g all
  intro step _ _ _ G _ D sph six size g all r U state
  by_cases ok : TaitColorable G
  · exact gain_of_tait g state.narrow ok
  let uniq := unique_edges D sph g six.1
  exact step G D sph six size g all
    (contour_supply D sph g six (erase_single D sph g all) ok)
    (mark_locks D sph g all ok)
    (triple_locks D sph uniq g (geometry D sph uniq g six) all ok) r U state

theorem onePair_of_overlap (h : OverlapRemaining) : OnePair :=
  onePair_of_residual (overlap_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
