import MettapediaFourColor.StraightPoleCrowdedWindow

/-!
# Progress from a crowded six-, seven- or eight-valent vertex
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

open Surround Port.Wheel

variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six all

theorem crowded_gain (state : Narrow G r U) (v : Face D)
    (size : 6 ≤ (H).degree v) (small : (H).degree v ≤ 8)
    (crowded : ∀ i j, (H).Adj v i → (H).Adj v j → i ≠ j →
      (H).degree i = 5 ∨ (H).degree j = 5) : ∃ q, Better G r q := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact window_gain D sph g six all state (crowded_window ok size small crowded)

end
end Sphere
end FourColor.Augment.Local.Straight
