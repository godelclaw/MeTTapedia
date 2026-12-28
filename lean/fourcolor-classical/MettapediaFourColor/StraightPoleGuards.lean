import MettapediaFourColor.StraightPoleAffordable
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleStairGain

/-!
# Native failures force the improved allowance and its equality case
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
variable (six : CubicDualInternallySixConnected G)
include g six

theorem guards_of_erase (erase : EraseLow H) (fail : ¬TaitColorable G) :
    Guards (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  have fields := low_wheels st erase
  have arcs := low_arcs st erase
  exact ⟨low_covered D sph g six fields fail,low_protected D sph g six arcs fail,
    fun _ _ _ _ => no_pentagon_tip D sph g six fields fail,
    fun _ _ => no_partner D sph g six fields fail,
    no_open D sph shared g ok arcs fail,
    fun win => fail (window_tait D sph shared g ok (low_open_of_erase st erase) win),
    fun _ _ lone f => fail (lone_fits D sph shared g ok fields lone f),
    direction_balance D sph g six⟩

theorem fortyFee_tait (erase : EraseLow H) (h : Affordable H) : TaitColorable G := by
  by_contra fail
  exact (h _ (Finset.Subset.refl _)).not_ge
    (fortyFee_needed (geometry D sph (unique_edges D sph g six.1) g six)
      (guards_of_erase D sph g six erase fail))

end
end Sphere
end FourColor.Augment.Local.Straight
