import MettapediaFourColor.LocalPortRollingBinary
import MettapediaFourColor.StraightCurrent

/-!
# Recovering an exterior colouring through binary comparisons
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

open Port.Dual.Rolling.Current

variable (pass : Current.Passed)
include pass

theorem count_circuit_repair {S : Face D → Prop} (net : Current.Circuit B S) :
    ∃ i j, (H).Adj i j ∧ S i ∧ ∀ p, Defect H i j p →
      ∃ q, Vertex.Route (erase H S) p q ∧ Vertex.Proper H q :=
  net.binary_repair pass (ribbon_plane D sph g six) (slope_cuts D sph _ g aGeo)
    (basic_atlas D sph _ g aGeo)

include state all

theorem count_circuit_gain {S : Face D → Prop} (net : Current.Circuit B S) :
    ∃ q, Better G r q := by
  obtain ⟨_,_,e,_,fix⟩ := count_circuit_repair D sph g six pass net
  obtain ⟨_,start⟩ := open_edge D sph g e all
  obtain ⟨_,_,ok⟩ := fix _ start
  exact from_colour D sph g state ok


end
end Sphere
end FourColor.Augment.Local.Straight
