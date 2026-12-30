import MettapediaFourColor.StraightRoom

/-!
# What remains after accounting for shared corners and repeated visits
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

open Port.Dual.Rolling

/-- The remaining geometric problem after a successful finite test. -/
def RoomRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    let K := dual D sph
    let B := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply B → LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    Toll.Contacts K → Toll.NoDiamond B → ContactFrontier B (mass K) →
    Destinations (geometry D sph (unique_edges D sph g six.1) g six) →
    ReachableEnds B (mass K) →
    let geo := geometry D sph (unique_edges D sph g six.1) g six
    Flag.Room geo → Flag.Separated geo →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem current_of_room (pass : CurrentTests) (h : RoomRemaining) : CurrentRemaining := by
  intro V _ _ G _ D sph six size g K B all geom marks triple joint pairs diamond previous dest
    ends r U state
  by_contra fail
  obtain ⟨room,sep⟩ := space D sph g six state.narrow all pass fail
  exact fail (h G D sph six size g all geom marks triple joint pairs diamond previous
    dest ends room sep r U state)

variable (pass : CurrentTests) (h : RoomRemaining)
include pass h

theorem persist_of_room : PersistRemaining :=
  persist_of_current pass (current_of_room pass h)

theorem onePair_of_room : OnePair :=
  onePair_of_current pass (current_of_room pass h)

theorem fourColor_of_room : FourColorTheorem :=
  fourColor_of_current pass (current_of_room pass h)

theorem drawing_of_room {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  d.colorable (fourColor_of_room pass h)

end
end Sphere
end FourColor.Augment.Local.Straight
