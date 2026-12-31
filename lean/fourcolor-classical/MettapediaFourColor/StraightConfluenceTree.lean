import MettapediaFourColor.LocalPortConfluenceTree
import MettapediaFourColor.StraightConfluence

/-!
# A repeated opening yields a colouring

Every branch is counted on the common exterior. No two patches
need to be disjoint.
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

include g geo

open Port.Dual.Rolling.Confluence

variable {S : Face D → Prop} {e a : Face D × Face D}
  {l m : List (Face D × Face D)} {p : Face D → Ink}

theorem confluence_balance {P : (Face D → Ink) → Prop}
    (st : Stable (erase H S) P) (no : ∀ t, P t → ¬ Vertex.Proper H t) :
    Rolling.Confluence.Balanced R S P := by
  intro h b rim dx dy dm dz cover
  exact confluence_count D sph uniq g geo rim dx dy dm dz ⟨Triple.restrict st cover,no⟩

theorem confluence_forward (t : Tree R S e l) (atLeaf : a ∈ l)
    (start : Defect H a.1 a.2 p) :
    ∃ w, Vertex.Route (erase H S) p w ∧ (Vertex.Proper H w ∨ Defect H e.1 e.2 w) := by
  let P := Vertex.Route (erase H S) p
  by_cases ok : ∃ w, P w ∧ Vertex.Proper H w
  · obtain ⟨w,r,k⟩ := ok
    exact ⟨w,r,.inl k⟩
  have st : Stable (erase H S) P := .orbit _ _
  have bad : ∀ w, P w → ¬ Vertex.Proper H w := fun w r k => ok ⟨w,r,k⟩
  have eq := t.sum ⟨basic_atlas D sph uniq g geo,st,bad⟩
    (confluence_balance D sph uniq g geo st bad)
  have pay : 0 < atEdge P H a := counted.mpr ⟨_,start,.refl⟩
  have count : 0 < atEdge P H e := eq.symm ▸ Rolling.Confluence.sum_pos atLeaf pay
  obtain ⟨w,z,k⟩ := counted.mp count
  exact ⟨w,k,.inr z⟩

theorem confluence_loop (t : Tree R S e (l ++ e :: m)) (atLeaf : a ∈ l ++ m)
    (start : Defect H a.1 a.2 p) :
    ∃ w, Vertex.Route (erase H S) p w ∧ Vertex.Proper H w := by
  by_contra no
  let P := Vertex.Route (erase H S) p
  have st : Stable (erase H S) P := .orbit _ _
  have bad : ∀ w, P w → ¬ Vertex.Proper H w := fun w r k => no ⟨w,r,k⟩
  exact t.no_extra ⟨basic_atlas D sph uniq g geo,st,bad⟩
    (confluence_balance D sph uniq g geo st bad) atLeaf (counted.mpr ⟨_,start,.refl⟩)

theorem confluence_loop_gain (t : Tree R S e (l ++ e :: m)) (side : l ++ m ≠ [])
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q := by
  obtain ⟨a,atLeaf⟩ := List.exists_mem_of_ne_nil _ side
  have hx : a ∈ l ++ e :: m := by
    simp only [List.mem_append,List.mem_cons] at atLeaf ⊢
    exact atLeaf.imp_right Or.inr
  obtain ⟨_,d⟩ := open_edge D sph g (t.adj a hx) all
  obtain ⟨_,_,p⟩ := confluence_loop D sph uniq g geo t atLeaf d
  exact from_colour D sph g state p

end
end Sphere
end FourColor.Augment.Local.Straight
