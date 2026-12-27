import MettapediaFourColor.StraightPoleNarrow
import MettapediaFourColor.StraightPolePairs
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Arbitrary branching with well separated companions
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


open Port.Wheel Surround Port.Dual.Moment.Chamber
variable {r : V → F2} {U : Finset V}
  (six : CubicDualInternallySixConnected G)
include g six

theorem narrow_colour (s : Separated H 4) (room : narrowCost H < 12) :
    TaitColorable G := by
  by_contra no
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have fields := fields_from_geometry D sph g six (.inl s.clear)
  have cov := covered D sph g six fields no
  have thin := uncrowded_sparse D sph g six s.clear no
  exact no (seven_colour D sph g six fields
    (narrow_rule ok cov thin s room (direction_balance D sph g six)))

theorem wide_colour (s : Separated H 5) : TaitColorable G :=
  narrow_colour D sph g six s.four (by rw [s.zero]; decide)

theorem narrow_gain (state : Narrow G r U) (s : Separated H 4) (room : narrowCost H < 12) :
    ∃ q, Better G r q :=
  gain_of_tait g state (narrow_colour D sph g six s room)

/-- In the absence of a close triple, only pairs at distance exactly five
can contribute to the obstruction. -/
theorem narrow_forced (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) : ¬Separated H 4 ∨ 12 ≤ narrowCost H := by
  by_cases s : Separated H 4
  · exact .inr (le_of_not_gt fun h => no (narrow_gain D sph g six initial.narrow s h))
  exact .inl s

end
end Sphere
end FourColor.Augment.Local.Straight
