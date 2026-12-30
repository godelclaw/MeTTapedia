import MettapediaFourColor.LocalPortRollingPort
import MettapediaFourColor.StraightTrailGain
import MettapediaFourColor.StraightHalfResidual
import MettapediaFourColor.StraightHexPaths

/-!
# Following every adjacent pentagon pair in the spherical dual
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

theorem ribbon_plane : Rolling.Plane B :=
  fun {_ _} ch room joined => plate_plane D sph g six ch room joined

variable (pass : Rolling.Tests)
include pass in
theorem ribbon_repair {t u : Rolling.Flag H} (l : t.Launch) (w : Flag.Walk aGeo t u)
    (last : (H).degree u.z = 5) {p : Face D → Ink} (field : Defect H u.y u.z p) :
    ∃ q, Vertex.Route (erase H (Flag.visited aGeo t)) p q ∧
      Vertex.Proper H q :=
  w.repair (ribbon_plane D sph g six) pass l.1 l.2.1 l.2.2 last field

include state all pass

theorem rolling_gain {t u : Rolling.Flag H} (l : t.Launch) (w : Flag.Walk aGeo t u)
    (last : (H).degree u.z = 5) : ∃ q, Better G r q := by
  obtain ⟨_, field⟩ := open_edge D sph g u.yz all
  obtain ⟨_, _, ok⟩ := ribbon_repair D sph g six pass l w last field
  exact from_colour D sph g state ok

theorem ends_high (fail : ¬∃ q, Better G r q) :
    Flag.EndsHigh (geometry D sph (unique_edges D sph g six.1) g six) := by
  intro t u start walk ne
  have min := (geometry D sph (unique_edges D sph g six.1) g six).minimum_degree u.z
  by_contra! low
  change 5 ≤ (H).degree u.z at min
  change (H).degree u.z ≠ 6 at ne
  change (H).degree u.z < 7 at low
  exact fail (rolling_gain D sph g six state all pass start walk (by omega))

end
end Sphere
end FourColor.Augment.Local.Straight
