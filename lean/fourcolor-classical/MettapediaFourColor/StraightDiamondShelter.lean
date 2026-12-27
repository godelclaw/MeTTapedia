import MettapediaFourColor.StraightDiamondPatch
import MettapediaFourColor.LocalPortDiamondSink
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Every coupled pentagon leads to a sheltered patch if no gain is possible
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


open Diamond

variable {x y u h t : Face D} {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U)
  (no : ¬∃ q, Better G r q)

include g geo all state no

theorem no_tip (w : Diamond.Seam H (Low H) x y h t) : NoFifth H y t := by
  intro v adj edge five
  obtain ⟨_,op⟩ := open_edge D sph g w.first.1 all
  have free : Low H v := five.le.trans (by decide)
  obtain ⟨_,_,good⟩ := w.block_cap (diamond_atlas D sph uniq g geo) edge adj free five op
  exact no (from_colour D sph g state good)

/-- Even the terminal opening belongs to the initial exterior class.
The exterior here keeps all edges between vertices of degree at least seven. -/
theorem sheltered {p : Face D → Ink} (c : Coupled H x) (xu : (H).Adj x u)
    (op : Defect H x u p) :
    ∃ z v q, Coupled H z ∧ Reach H (Low H) x z ∧ Sheltered R z ∧
      (H).Adj z v ∧ Vertex.Route (erase H (Low H)) p q ∧ Defect H z v q := by
  rcases reached (S := Low H) (diamond_atlas D sph uniq g geo) xu op with
    ⟨_,_,good⟩ | ⟨z,v,q,walk,sink,edge,route,defect⟩
  · exact (no (from_colour D sph g state good)).elim
  have guard := at_sink geo (fun _ _ _ _ w => no_tip D sph uniq g geo all state no w) z sink
  exact ⟨z,v,q,stays walk c,walk,guard,edge,route,defect⟩

theorem every_patch (c : Coupled H x) :
    ∃ z, Coupled H z ∧ Reach H (Low H) x z ∧ Sheltered R z := by
  obtain ⟨v,e,_⟩ := c.2
  obtain ⟨_,op⟩ := open_edge D sph g e all
  obtain ⟨z,_,_,d,path,t,_⟩ := sheltered D sph uniq g geo all state no c e op
  exact ⟨z,d,path,t⟩

end
end Sphere
end FourColor.Augment.Local.Straight
