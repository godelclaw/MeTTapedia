import MettapediaFourColor.StraightPoleStripGuards
import MettapediaFourColor.StraightPoleArcField
import MettapediaFourColor.LocalPortFloodGeometryFields
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The strip constraints follow from the sphere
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

theorem strip_guards (sep : SeparateStars H) (fail : ¬TaitColorable G) :
    StripGuards (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  have fields := low_of_wheels (fields_from_geometry D sph g six (.inl sep.clear))
  have arcs : LowArcs H := fun _ _ _ e _ _ _ => arc_field ok st sep.clear e
  refine ⟨sep,low_covered D sph g six fields fail,low_protected D sph g six arcs fail,
    fun _ _ _ _ => no_pentagon_tip D sph g six fields fail,
    fun _ _ => no_partner D sph g six fields fail,
    no_open D sph shared g ok arcs fail,
    fun _ high f => fail (lone_fits D sph shared g ok fields (sep.lone ok high) f),
    direction_balance D sph g six,?_,
    fun {_} c => fail (short_strip D sph shared g ok sep.clear c),
    fun {_} c => fail (tip_strip D sph shared g ok sep.clear c),
    fun {_} c => fail (turn_strip D sph shared g ok sep.clear c)⟩
  intro w l m row j a b c e
  obtain ⟨_,proper⟩ := across_route ok (multi_disks D sph shared g ok) st sep.clear m row j a b c e
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact fail (read.colour sph g proper)

end
end Sphere
end FourColor.Augment.Local.Straight
