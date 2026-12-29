import MettapediaFourColor.StraightCubeGain
import MettapediaFourColor.LocalPortTrailPlate

/-!
# Universal path criterion for two rounds on a connected embedded patch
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

open Port.Vertex.Cube

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {x y : Face D} {z : Fin 8 → Face D} {p : Face D → Ink}

open Port.Wheel Vertex.Trail
variable {P : Plate} {u : P.Label → Face D}
  (h : P.Chart (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) u)
  (boundary : P.Boundary) (conn : P.Joined)

include h boundary conn

theorem plate_plane :
    PlanarCuts (P.chartGraph H u) (u ∘ P.rim) := by
  let uniq := unique_edges D sph g six.1
  have geo := geometry D sph uniq g six
  exact plane (plate_integrates D sph uniq g geo h boundary conn).1 (h.sides geo boundary)
    (plate_divides D sph uniq g geo h boundary conn)

/-- The proposed paths can be tested using the original field and
the boundary alone. This is equivalent to actual two-round repair. -/
theorem trail_iff (ok : Vertex.Proper (P.chartGraph H u) p) :
    Admits H P u p ↔ Repairs H P u p := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  exact chart geo h boundary (plate_plane D sph g six h boundary conn) ok

theorem trail_route (ok : Vertex.Proper (P.chartGraph H u) p) (paths : Admits H P u p) :
    ∃ r, Vertex.Route (P.chartGraph H u) p r ∧ Vertex.Proper H r := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  exact complete geo h boundary (plate_plane D sph g six h boundary conn) ok paths

include state in
theorem trail_gain (ok : Vertex.Proper (P.chartGraph H u) p) (paths : Admits H P u p) :
    ∃ t, Better G s t := by
  obtain ⟨_,_,good⟩ := trail_route D sph g six h boundary conn ok paths
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g good)

end
end Sphere
end FourColor.Augment.Local.Straight
