import MettapediaFourColor.StraightPoleOverlapRemaining
import MettapediaFourColor.StraightPolePersistClass

/-!
# The residual with coherent openings and retained marks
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


def PersistRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
    LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem persist_iff : ResidualGain ↔ PersistRemaining := by
  constructor
  · intro step _ _ _ G _ D sph six size g all _ _ _ _
    exact step G D sph six size g all
  intro step
  apply overlap_iff.mpr
  intro _ _ _ G _ D sph six size g all supply one three r U state
  rcases persist_or_gain D sph g state.narrow all with done|joint
  · exact done
  exact step G D sph six size g all supply one three joint r U state

theorem onePair_of_persistence (h : PersistRemaining) : OnePair :=
  onePair_of_residual (persist_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
