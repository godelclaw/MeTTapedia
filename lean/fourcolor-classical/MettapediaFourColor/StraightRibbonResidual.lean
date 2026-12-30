import MettapediaFourColor.StraightRibbon
import MettapediaFourColor.StraightRibbonLaunch

/-!
# Charging the ends of straight walks in the residual map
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

/-- All the surviving maps have enough different receiving corners.
The bound counts both orientations on a low-low edge when its ends
have the same degree. -/
structure Destinations {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    {R : Data K} (geo : WheelGeometricDomain.Data R) : Prop where
  singles : ∀ i, ¬Plate.Twins K i
  high : Flag.EndsHigh geo
  starts : Relay.partners K ≤ Nat.card {t : Flag K // t.Launch}
  room : Nat.card {t : Flag K // t.Launch} ≤ Nat.card {u : Flag K // u.Receiving}
  many : 24 ≤ Nat.card {u : Flag K // u.Receiving}

/-- The remaining geometric problem after a successful finite test. -/
def RibbonRemaining : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
    let K := dual D sph
    let B := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ContourSupply B → LockedMarks D sph → LockedTriples D sph → Persistent D sph →
    Toll.Contacts K → Toll.NoDiamond B → ContactFrontier B (mass K) →
    Destinations (geometry D sph (unique_edges D sph g six.1) g six) →
    ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q

variable (pass : Rolling.Tests) (h : RibbonRemaining)
include pass h

theorem frontier_of_ribbon : FrontierRemaining := by
  intro V _ _ G _ D sph six size g K B all geom marks triple joint pairs diamond previous r U state
  by_contra fail
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  have no : ∀ i, ¬Plate.Twins K i := by
    intro i f
    obtain ⟨_, ok⟩ := four_twins D sph g six all f
    exact fail (from_colour D sph g state.narrow ok)
  have high : Flag.EndsHigh geo := ends_high D sph g six state.narrow all pass fail
  obtain ⟨f, _⟩ := Flag.received high
  have starts := launches geo no
  have room := Nat.card_le_card_of_injective f f.injective
  have dest : Destinations geo :=
    ⟨no, high, starts, room, pairs.darts.trans (starts.trans room)⟩
  exact fail (h G D sph six size g all geom marks triple joint pairs diamond previous
    dest r U state)

theorem persist_of_ribbon : PersistRemaining :=
  persist_of_frontier (frontier_of_ribbon pass h)

theorem onePair_of_ribbon : OnePair :=
  onePair_of_frontier (frontier_of_ribbon pass h)

theorem fourColor_of_ribbon : FourColorTheorem :=
  fourColor_of_frontier (frontier_of_ribbon pass h)

theorem drawing_of_ribbon {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  d.colorable (fourColor_of_ribbon pass h)

end
end Sphere
end FourColor.Augment.Local.Straight
