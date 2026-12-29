import MettapediaFourColor.StraightRelayGain
import MettapediaFourColor.StraightPolePersistRemaining

/-!
# A contact bound on every residual without gain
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

open Surround

theorem persist_of_relay (solve :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
      (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
      (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
      ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
      LockedMarks D sph → LockedTriples D sph → Persistent D sph →
      (let H := dual D sph
       120 + Relay.reserve H ≤ Relay.burden H + 4 * Relay.partners H ∧
       Relay.burden H ≤ 14 * (Relay.sites H).card) →
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  intro V _ _ G _ D sph six size g all supply one three joint r U state
  by_contra fail
  have req : 120 + Relay.reserve (dual D sph) ≤
      Relay.burden (dual D sph) + 4 * Relay.partners (dual D sph) :=
    le_of_not_gt fun low => fail (relay_gain D sph g six all state.narrow low)
  exact fail (solve G D sph six size g all supply one three joint
    ⟨req,Relay.limit_sum (geometry D sph (unique_edges D sph g six.1) g six)⟩ r U state)

end
end Sphere
end FourColor.Augment.Local.Straight
