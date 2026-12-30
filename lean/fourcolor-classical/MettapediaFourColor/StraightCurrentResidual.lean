import MettapediaFourColor.StraightCurrent

/-!
# Reducing geometric escape to the absence of a terminal set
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

structure CurrentTests : Prop where
  short : close (layout one).unfilled = ∅
  second : close (layout two).unfilled = ∅
  pass : Current.Passed

theorem CurrentTests.rolling (t : CurrentTests) : Rolling.Tests :=
  ⟨t.short,t.second,t.pass.long⟩

/-- The remaining geometric problem after a successful finite test. -/
def CurrentRemaining : Prop :=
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
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

theorem ribbon_of_current (pass : Current.Passed) (h : CurrentRemaining) :
    RibbonRemaining := by
  intro V _ _ G _ D sph six size g K B all geom marks triple joint pairs diamond previous dest
    r U state
  by_contra fail
  have ends := current_ends D sph g six state.narrow all pass fail
  exact fail (h G D sph six size g all geom marks triple joint pairs diamond previous
    dest ends r U state)

variable (pass : CurrentTests) (h : CurrentRemaining)
include pass h

theorem persist_of_current : PersistRemaining :=
  persist_of_ribbon pass.rolling (ribbon_of_current pass.pass h)

theorem onePair_of_current : OnePair :=
  onePair_of_ribbon pass.rolling (ribbon_of_current pass.pass h)

theorem fourColor_of_current : FourColorTheorem :=
  fourColor_of_ribbon pass.rolling (ribbon_of_current pass.pass h)

theorem drawing_of_current {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  d.colorable (fourColor_of_current pass h)

end
end Sphere
end FourColor.Augment.Local.Straight
