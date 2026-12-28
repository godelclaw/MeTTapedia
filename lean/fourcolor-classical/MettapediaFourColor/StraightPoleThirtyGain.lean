import MettapediaFourColor.StraightPoleFiveDemand
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Five distinct incidences at every bare pentagon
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
include g six

theorem thirty_needed (fields : LowWheels H) (fail : ¬TaitColorable G) :
    30 + tallExtras H ≤ sevenCount H + 2 * (exposedFives H).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply thirty ok (low_covered D sph g six fields fail)
    (fun _ _ => no_partner D sph g six fields fail) (direction_balance D sph g six)
  intro a d lone p e f
  exact fail (lone_fits D sph shared g ok fields lone (single_seven d lone e f))

theorem thirty_of_erase (erase : EraseLow H)
    (few : sevenCount H + 2 * (exposedFives H).card < 30 + tallExtras H) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let st := actual D sph shared g (geometry D sph shared g six)
  by_contra no
  exact few.not_ge (thirty_needed D sph g six (low_wheels st erase) no)

theorem thirty_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (few : sevenCount H + 2 * (exposedFives H).card < 30 + tallExtras H) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact few.not_ge (thirty_needed D sph g six
    (low_of_wheels (wheel_fields D sph g all)) no)

end
end Sphere
end FourColor.Augment.Local.Straight
