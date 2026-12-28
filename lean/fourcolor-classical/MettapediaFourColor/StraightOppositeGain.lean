import MettapediaFourColor.LocalPortOppositeRelay
import MettapediaFourColor.StraightDiamondDisk

/-!
# Selecting a single exit on the spherical dual

Every requested octagon is an actual planar disk. In particular a
seven with a row of three fives needs only one specified opposite five
to relay through a six to an exterior five. A one-zero flow on the
input edge supplies the initial colouring. All exchanges take place on
the same physical exterior.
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


open ExceptionalOverlap EvenWheelBoundaryReading
open Port.Wheel

include g

theorem opposite_cuts : Opposite.Cuts R := by
  intro h J Y b r
  exact planar_disk D sph uniq g (I := Opposite.core h J) (h := h)
    (.inr rfl) (b.wheel.spoke 1) (Opposite.star b) (Opposite.distinct b)
    (by decide) (Opposite.far b) (Opposite.sectors b r) (Opposite.account b r)

include geo

theorem opposite_repair (d : (H).Dart) (deg : (H).degree d.fst = 7)
    (first : ∀ i : Fin 7, i.val < 3 → (H).degree (petal (n := 2) R d i) = 5)
    (left : Bool) (side : Opposite.near H (petal (n := 2) R d)
      (Fan.before (n := 2) geo d deg) left)
    {p : Face D → Ink} (start : Defect H d.fst (petal (n := 2) R d 1) p) :
    ∃ q, Vertex.Route (erase H (Opposite.patch d.fst (petal (n := 2) R d)
      (Fan.before (n := 2) geo d deg) left)) p q ∧ Vertex.Proper H q := by
  have row := Triple.read_row geo d deg first
  have hub := Triple.read_order geo d deg
  exact Opposite.repair (basic_atlas D sph uniq g geo) (opposite_cuts D sph uniq g)
    row hub (at_hub D sph uniq g hub (by decide)) first left side start

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U)
include all state

theorem opposite_gain (d : (H).Dart) (deg : (H).degree d.fst = 7)
    (first : ∀ i : Fin 7, i.val < 3 → (H).degree (petal (n := 2) R d i) = 5)
    (left : Bool) (side : Opposite.near H (petal (n := 2) R d)
      (Fan.before (n := 2) geo d deg) left) : ∃ q, Better G r q := by
  obtain ⟨_,start⟩ := open_edge D sph g ((Triple.read_row geo d deg first).wheel.spoke 1) all
  obtain ⟨_,_,good⟩ := opposite_repair D sph uniq g geo d deg first left side start
  exact from_colour D sph g state good

theorem opposite_cycle_gain {S : Face D → Prop} {e : (H).Dart}
    (chain : Relation.TransGen (Opposite.Step R S) e e) : ∃ q, Better G r q := by
  obtain ⟨_,start⟩ := open_edge D sph g e.adj all
  obtain ⟨_,_,good⟩ := Opposite.closes (basic_atlas D sph uniq g geo)
    (opposite_cuts D sph uniq g) chain start
  exact from_colour D sph g state good

end
end Sphere
end FourColor.Augment.Local.Straight
