import MettapediaFourColor.StraightPoleLastRules
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Supply the last-site laws either by erasure or by exterior geometry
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


open Surround Port.Wheel Parallel Ternary Window
variable (six : CubicDualInternallySixConnected G)
include g six

theorem last_rules (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    LastRules (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  have fields : LowWheels H := by
    rcases start with erase|clear
    · exact low_wheels st erase
    exact low_of_wheels (fields_from_geometry D sph g six (.inl clear))
  have cov := low_covered D sph g six fields fail
  have alone : ApartBare H := fun _ _ => no_partner D sph g six fields fail
  refine ⟨cov,fun _ _ _ _ => no_pentagon_tip D sph g six fields fail,alone,?_,
    fun _ _ lone f => fail (lone_fits D sph shared g ok fields lone f),
    direction_balance D sph g six,?_⟩
  · rcases start with erase|clear
    · exact (stair_needed D sph g six erase fail).1
    intro a z t m c l s
    obtain ⟨_,chart,_⟩ := stair_at ok cov alone m c l s
    exact fail (short_strip D sph shared g ok clear chart)
  intro w l m row j a b c e
  rcases start with erase|clear
  · obtain ⟨d,f,h⟩ := rim_read ok (k := 1) m (row.add j)
    apply fail
    apply window_tait D sph shared g ok (low_open_of_erase st erase)
    refine ⟨1,d,acrossSix,by rw [f,m],acrossSix_works,?_⟩
    intro i
    dsimp only
    rw [h]
    fin_cases i <;> first | exact .inl rfl | exact .inr a | exact .inr b | exact .inr c | exact .inr e
  obtain ⟨_,proper⟩ := across_route ok (multi_disks D sph shared g ok) st clear m row j a b c e
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact fail (read.colour sph g proper)

end
end Sphere
end FourColor.Augment.Local.Straight
