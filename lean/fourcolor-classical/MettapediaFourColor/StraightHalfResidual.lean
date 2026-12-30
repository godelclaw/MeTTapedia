import MettapediaFourColor.StraightHalf

/-!
# The residual step with terminal pentagon components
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


open GoertzelV24SimpleGraphTaitBridge ReferenceEvenWheelExclusion
open GoertzelV24StellarTaitReduction
open ReferenceRotationRealization (sourceMap_admitted)
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

/-- Still open. Every touching pair leads to a component where
there is no further link to any paired pentagon. All opening
counts refer to the same graph. -/
def FrontierRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    let K := dual D sph
    let B := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply B → LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    Toll.Contacts K → Toll.NoDiamond B → ContactFrontier B (mass K) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem touching_of_frontier (h : FrontierRemaining) : TouchingRemaining := by
  intro V _ _ G _ D sph six size g all geom marks triple joint pairs diamond s U state
  by_contra fail
  let uniq := unique_edges D sph g six.1
  have limits := frontier D sph uniq g (geometry D sph uniq g six) state.narrow all fail
  exact fail (h G D sph six size g all geom marks triple joint pairs diamond limits s U state)

theorem persist_of_frontier (h : FrontierRemaining) : PersistRemaining :=
  persist_of_touching (touching_of_frontier h)

theorem onePair_of_frontier (h : FrontierRemaining) : OnePair :=
  onePair_of_touching (touching_of_frontier h)

theorem fourColor_of_frontier (h : FrontierRemaining) : FourColorTheorem :=
  fourColor_of_touching (touching_of_frontier h)

theorem drawing_of_frontier (h : FrontierRemaining) {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  d.colorable (fourColor_of_frontier h)

end
end Sphere
end FourColor.Augment.Local.Straight
