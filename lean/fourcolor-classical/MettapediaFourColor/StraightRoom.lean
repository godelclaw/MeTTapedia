import MettapediaFourColor.LocalPortRollingRoom
import MettapediaFourColor.StraightCurrentResidual

/-!
# A native gain when competing walks run out of space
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Vertex.Exchange Vertex.Exchange.Star.Double
open GoertzelV24TwoDefectParity

open Port.Dual.Rolling

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)

local notation "aGeo" => (geometry D sph (unique_edges D sph g (And.left six)) g six)

variable (pass : CurrentTests)
include pass in
theorem room_repair (few : ¬Flag.Room aGeo) :
    ∃ a b, Current.Opportunity H (Flag.Common aGeo a b) :=
  Flag.overfull aGeo pass.rolling pass.pass (ribbon_plane D sph g six)
    (slope_cuts D sph _ g aGeo) (basic_atlas D sph _ g aGeo) few

include state all
omit six in
theorem opportunity_gain {S : Face D → Prop} (hit : Current.Opportunity H S) :
    ∃ q, Better G r q := by
  obtain ⟨_,_,e,_,fix⟩ := hit
  obtain ⟨_,start⟩ := open_edge D sph g e all
  obtain ⟨_,_,ok⟩ := fix _ start
  exact from_colour D sph g state ok

include pass

theorem room_gain (few : ¬Flag.Room aGeo) : ∃ q, Better G r q := by
  obtain ⟨_,_,hit⟩ := room_repair D sph g six pass few
  exact opportunity_gain D sph g state all hit

theorem space (fail : ¬∃ q, Better G r q) : Flag.Room aGeo ∧ Flag.Separated aGeo := by
  have ends := ends_high D sph g six state all pass.rolling fail
  refine Flag.room ends pass.pass (ribbon_plane D sph g six) (slope_cuts D sph _ g aGeo)
    (basic_atlas D sph _ g aGeo) ?_
  exact fun _ _ hit => fail (opportunity_gain D sph g state all hit)

end
end Sphere
end FourColor.Augment.Local.Straight
