import MettapediaFourColor.StraightDiamondGain
import MettapediaFourColor.LocalPortDiamondPair
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Pentagon paths on the spherical dual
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


variable {S A : Face D → Prop} {x y u h t : Face D} {p : Face D → Ink}
include g geo

/-- Only one conflict is needed anywhere in the sending set. -/
theorem patch_route (send : ∀ z, A z → ∃ v, Diamond.Across H S z v ∧ A v)
    (start : A x) (xu : (H).Adj x u) (op : Defect H x u p) :
    ∃ q, Vertex.Route (erase H S) p q ∧ Vertex.Proper H q :=
  Diamond.finish (diamond_atlas D sph uniq g geo) send start xu op

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U)

include all state

theorem patch_gain (send : ∀ z, A z → ∃ v, Diamond.Across H S z v ∧ A v)
    (start : A x) (xu : (H).Adj x u) : ∃ q, Better G r q := by
  obtain ⟨_,op⟩ := open_edge D sph g xu all
  obtain ⟨_,_,good⟩ := patch_route D sph uniq g geo send start xu op
  exact from_colour D sph g state good

theorem exposed_pair (w : Diamond.Seam H S x y h t) (l : Diamond.Exposed H S x)
    (m : Diamond.Exposed H S y) : ∃ q, Better G r q := by
  obtain ⟨_,op⟩ := open_edge D sph g w.first.1.symm all
  obtain ⟨_,_,good⟩ := w.repair (diamond_atlas D sph uniq g geo) l m w.first.1.symm op
  exact from_colour D sph g state good

theorem exposed_path (w : Diamond.Seam H S x y h t) (m : Diamond.Exposed H S y)
    (walk : Diamond.Along H S y x) : ∃ q, Better G r q := by
  obtain ⟨_,op⟩ := open_edge D sph g w.last.1.symm all
  obtain ⟨_,_,good⟩ := w.path (diamond_atlas D sph uniq g geo) m walk w.last.1.symm op
  exact from_colour D sph g state good

theorem patch_end (start : A x) (xu : (H).Adj x u) (no : ¬ ∃ q, Better G r q) :
    ∃ z, Diamond.Terminal H S A z := by
  obtain ⟨_,op⟩ := open_edge D sph g xu all
  rcases Diamond.finish_or_terminal (S := S) (diamond_atlas D sph uniq g geo) start xu op with
    ⟨_,_,good⟩ | ⟨z,_,_,last,_⟩
  · exact (no (from_colour D sph g state good)).elim
  exact ⟨z,last⟩

end
end Sphere
end FourColor.Augment.Local.Straight
