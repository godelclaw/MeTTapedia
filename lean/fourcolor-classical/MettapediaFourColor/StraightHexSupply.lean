import MettapediaFourColor.StraightHexHits
import MettapediaFourColor.StraightIsolatedResidual

/-!
# A two-transversal supply question on the remaining spherical triangulations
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

open Surround


open HexTurn

/-- An open assertion about binary choices on the actual triangulation.
Every edge can already be missed separately. The two sets sought now
must partition the vertices of degree at least six. -/
def TransversalSupply : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    let K := dual D sph
    let B := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    Toll.Contacts K → Toll.NoDiamond B →
    (∀ ⦃x y⦄, K.Adj x y → MissEdge K x y) → (∀ x, ¬Plate.Twins K x) → TwoHits K

theorem touching_of_transversals (h : TransversalSupply) : TouchingRemaining := by
  intro V _ _ G _ D sph six size g all _ _ _ _ contacts diamond s U state
  by_contra fail
  obtain ⟨single,nopair,_⟩ := obstruction_at_fives D sph g six state.narrow all fail
  exact fail (hits_gain D sph g six state.narrow all
    (h G D sph six size g contacts diamond single nopair))

theorem persist_of_transversals (h : TransversalSupply) : PersistRemaining :=
  persist_of_touching (touching_of_transversals h)

theorem residual_of_transversals (h : TransversalSupply) : ResidualGain :=
  touching_iff.mpr (touching_of_transversals h)

theorem onePair_of_transversals (h : TransversalSupply) : OnePair :=
  onePair_of_touching (touching_of_transversals h)

theorem fourColor_of_transversals (h : TransversalSupply) : FourColorTheorem :=
  fourColor_of_touching (touching_of_transversals h)

theorem drawing_of_transversals (h : TransversalSupply) {W : Type*} [Finite W]
    {H : SimpleGraph W} (d : PlaneDrawing H) : H.Colorable 4 :=
  drawing_of_touching (touching_of_transversals h) d

end
end Sphere
end FourColor.Augment.Local.Straight
