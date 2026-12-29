import MettapediaFourColor.StraightLevyGain
import MettapediaFourColor.LocalPortLevyTen
import MettapediaFourColor.StraightRayResidual

/-! # The obstruction left by the two-sided bend calculation -/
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
open Pentads Curvature

def LevyPressure {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [H.LocallyFinite] :=
  ∀ s ⊆ Fives H, Ray.Closed H s →
    36 ≤ Levy.balance H s ∧
    (Curvature.Together H s → 3 < s.card → 10 ≤ (Fives H \ s).card)

theorem levy_pressure {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (six : CubicDualInternallySixConnected G)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (fail : ¬∃ q, Better G r q) :
    LevyPressure (dual D sph) := by
  intro s sub closed
  have start : OpenNear D sph s := ray_open D sph g all
  have limit : 36 ≤ Levy.balance (dual D sph) s := by
    exact le_of_not_gt fun low => fail (gain_of_tait g state
      (levy_solve D sph g six sub start closed low))
  refine ⟨limit,fun k n => le_of_not_gt fun few => ?_⟩
  let a := geometry D sph (unique_edges D sph g six.1) g six
  exact limit.not_gt (Levy.ten a (Port.Height.Flood.connected D sph).preconnected
    (dual_euler D sph g six) k sub closed n few)

theorem persist_of_levy (solve :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
      (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
      (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
      ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
      LockedMarks D sph → LockedTriples D sph → Persistent D sph →
      (let H := dual D sph
       120 + Relay.reserve H ≤ Relay.burden H + 4 * Relay.partners H ∧
       Relay.burden H ≤ 14 * (Relay.sites H).card) →
      RayPressure (dual D sph) → LevyPressure (dual D sph) →
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  apply persist_of_junction
  intro V _ _ G _ D sph six size g all supply one three joint relay ray r U state
  by_contra fail
  exact fail (solve G D sph six size g all supply one three joint relay ray
    (levy_pressure D sph g six all state.narrow fail) r U state)
end
end Sphere
end FourColor.Augment.Local.Straight
