import MettapediaFourColor.SourceRegionEuler
import MettapediaFourColor.NativeSphericalCycleCut
import Mettapedia.GraphTheory.FourColor.GoertzelV24DeletedRegionEuler

/-!
# Exposure of the pure faces of a source region

Every dual edge incident to a wholly internal source face is an internal
source edge. Cubic incidence counting therefore bounds the actual dual
edge boundary of those faces by the region's facial deficit. The argument
allows cut vertices, bridges and repeated outer boundary vertices.
-/
namespace FourColor.SourceRegionDualBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24RotationVertexCutProfile
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationSystemPrimalEdgePresentation
open NativeTriangularDual
open GoertzelV24DeletedRegionEuler

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (low : ∀ v, 3 ≤ G.degree v)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "F" => SourceRegionEuler.faces rotation
local notation "edges" => edgeEquiv N (simple rotation sphere low)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere in
theorem incident_edges_le (side : V → Prop) :
    (vertexSetRegionEdges N (F side)).card ≤
      Nat.card (G.induce {v | side v}).edgeSet := by
  have subset : ((vertexSetRegionEdges N (F side)).image Subtype.val) ⊆
      graphEdgesAllOnSide G side := by
    intro e member
    obtain ⟨edge,incident,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨face,onEdge,pure⟩ := (mem_vertexSetRegionEdges_iff N (F side) edge).mp incident
    have boundary := (ActualDualRotation.mem_dual_endpoints R
      (NativeTriangularDual.two rotation sphere) edge face).mp onEdge
    have ends := orbitFaceBoundary_endpoints_on_side rotation side face
      ((mem_orbitFacesAllOnSide_iff _ _ _).mp pure) edge boundary
    exact (mem_graphEdgesAllOnSide_iff G side edge.val).mpr ⟨edge.property,ends⟩
  have count := Finset.card_le_card subset
  rw [Finset.card_image_iff.mpr Subtype.val_injective.injOn,
    card_graphEdgesAllOnSide_eq_card_inducedEdgeSet] at count
  simpa only [Nat.card_eq_fintype_card] using count

include sphere low in
theorem cut_edges_map (selected : Finset (OrbitFace R)) :
    (vertexSetCrossingEdges N selected).map (edges).toEmbedding =
      crossingEdgeFinset H (fun f => f ∈ selected) := by
  have membership (e : G.edgeSet) :
      edges e ∈ crossingEdgeFinset H (fun f => f ∈ selected) ↔
        e ∈ vertexSetCrossingEdges N selected := by
    let d := chosenDart R e
    have based : (R).edgeOf d = e := chosenDart_edgeOf R e
    rw [← based,NativeSphericalCycleCut.crosses_edge rotation sphere low]
    rw [mem_vertexSetCrossingEdges_iff]
    have endpoints : (N).endpoints ((R).edgeOf d) =
        {dartOrbitFace R d,dartOrbitFace R d.symm} :=
      (N).endpoints_eq_pair_of_mem ((N).mem_dartsOn.mpr rfl)
    unfold edgeCrossesVertexSet
    rw [endpoints]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    aesop
  ext e
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a,member,rfl⟩
    exact (membership a).mpr member
  · intro member
    obtain ⟨a,rfl⟩ := (edges).surjective e
    exact ⟨a,(membership a).mp member,rfl⟩

include sphere low in
theorem bound (side : V → Prop) :
    (crossingEdgeFinset H (fun f => f ∈ F side)).card + 3*(F side).card ≤
      2*Nat.card (G.induce {v | side v}).edgeSet := by
  have count := twice_regionEdges_card_eq_three_vertices_add_crossingEdges N
      (native_geometry rotation sphere).spherical.cubic (F side)
  have mapped := congrArg Finset.card (cut_edges_map rotation sphere low (F side))
  rw [Finset.card_map] at mapped
  have limit := incident_edges_le rotation sphere side
  omega

end
end FourColor.SourceRegionDualBoundary
