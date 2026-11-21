import MettapediaFourColor.SourceRegionFrontier

/-!
# Tight source density exposes exactly six dual edges

For two large connected original shores, the equality `e + 9 = 3 v`
forces an exact six-edge boundary of the wholly internal triangles.
Every internal edge is incident to such a triangle. Otherwise two
missing incidences would lower the dual cut below cyclic connectivity.
-/
namespace FourColor.SourceRegionSixBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24RotationVertexCutProfile
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24DeletedRegionEuler NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (side : V → Prop) (inside : (G.induce {v | side v}).Connected)
  (outside : (G.induce {v | ¬ side v}).Connected)
  (many : 7 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 9 = 3 * Nat.card {v // side v})

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "F" => SourceRegionEuler.faces rotation side
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees inside outside many opposite tight in
theorem count : (crossingEdgeFinset H (fun f => f ∈ F)).card = 6 ∧
    (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet := by
  have rank := SourceRegionEuler.exact_rank rotation sphere side inside outside
  have incidence := twice_regionEdges_card_eq_three_vertices_add_crossingEdges N
    (native_geometry rotation sphere).spherical.cubic F
  have mapped := congrArg Finset.card
    (SourceRegionDualBoundary.cut_edges_map rotation sphere (NativeFiveSixDual.low degrees) F)
  rw [Finset.card_map] at mapped
  have upper := SourceRegionDualBoundary.incident_edges_le rotation sphere side
  have width : (crossingEdgeFinset H (fun f => f ∈ F)).card ≤ 6 := by omega
  have chosen : 6 ≤ (F).card := by omega
  let selected (f : OrbitFace R) := f ∈ F
  have chosenCard : Nat.card {f // selected f} = (F).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe,selected]
  have vertices := Nat.card_congr (Equiv.sumCompl side)
  simp only [Nat.card_sum] at vertices
  have facePartition := Nat.card_congr (Equiv.sumCompl selected)
  simp only [Nat.card_sum] at facePartition
  have faceCard : Nat.card (OrbitFace R) = Fintype.card (OrbitFace R) :=
    Nat.card_eq_fintype_card
  rw [faceCard,chosenCard] at facePartition
  have allFaces := SourceRegionEuler.total_faces rotation sphere
  have otherMany : 6 ≤ Nat.card {f // ¬ selected f} := by omega
  have regular : (H).IsRegularOfDegree 3 :=
    (data rotation sphere (NativeFiveSixDual.low degrees)).toRotationSystem_isCubic_iff.mp
      (graph_geometry rotation sphere (NativeFiveSixDual.low degrees)).spherical.cubic
  have crossingCount := card_crossingEdgeFinset_eq_card_crossingSideDart (G := H) selected
  have crossingNat : Nat.card (CrossingSideDart H selected) =
      (crossingEdgeFinset H selected).card := by
    simpa only [← Nat.card_eq_fintype_card] using crossingCount.symm
  have leftCycle : HasCycleOnSide H selected :=
    CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) selected
      (Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card,chosenCard]; omega))
      (by
        simp only [← Nat.card_eq_fintype_card]
        change Nat.card (CrossingSideDart H selected) < Nat.card {f // selected f} + 2
        rw [crossingNat,chosenCard]
        exact width.trans_lt (by omega))
  have lower := CyclicFiveBoundary.five_le_crossing_card
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v))
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) selected leftCycle
    (by simpa only [← Nat.card_eq_fintype_card] using (show 3 ≤ _ from by omega))
  simp only [← Nat.card_eq_fintype_card] at lower
  rw [crossingNat] at lower
  change 5 ≤ (crossingEdgeFinset H (fun f => f ∈ F)).card at lower
  omega

include sphere degrees inside outside many opposite tight in
theorem covered (u v : V) (first : side u) (second : side v) (edge : G.Adj u v) :
    ∃ f ∈ F, (⟨s(u,v),edge⟩ : G.edgeSet) ∈ orbitFaceBoundary R f := by
  have subset : ((vertexSetRegionEdges N F).image Subtype.val) ⊆
      graphEdgesAllOnSide G side := by
    intro e member
    obtain ⟨a,incident,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨face,onEdge,pure⟩ := (mem_vertexSetRegionEdges_iff N F a).mp incident
    have boundary := (ActualDualRotation.mem_dual_endpoints R (two rotation sphere) a face).mp
      onEdge
    have ends := orbitFaceBoundary_endpoints_on_side rotation side face
      ((mem_orbitFacesAllOnSide_iff _ _ _).mp pure) a boundary
    exact (mem_graphEdgesAllOnSide_iff G side a.val).mpr ⟨a.property,ends⟩
  have counts := (count rotation sphere degrees side inside outside many opposite tight).2
  have imageCard := Finset.card_image_of_injective (vertexSetRegionEdges N F)
    (show Function.Injective (Subtype.val : G.edgeSet → Sym2 V) from Subtype.val_injective)
  have same : (vertexSetRegionEdges N F).image Subtype.val = graphEdgesAllOnSide G side := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [imageCard,card_graphEdgesAllOnSide_eq_card_inducedEdgeSet]
    simpa only [Nat.card_eq_fintype_card] using counts.ge
  have member : s(u,v) ∈ graphEdgesAllOnSide G side :=
    (mem_graphEdgesAllOnSide_iff G side _).mpr
      ⟨edge,fun w inside => by rcases Sym2.mem_iff.mp inside with rfl | rfl <;> assumption⟩
  rw [← same] at member
  obtain ⟨a,incident,raw⟩ := Finset.mem_image.mp member
  have equal : a = (⟨s(u,v),edge⟩ : G.edgeSet) := Subtype.ext raw
  obtain ⟨face,onEdge,pure⟩ := (mem_vertexSetRegionEdges_iff N F a).mp incident
  refine ⟨face,pure,?_⟩
  rw [← equal]
  exact (ActualDualRotation.mem_dual_endpoints R (two rotation sphere) a face).mp onEdge

end
end FourColor.SourceRegionSixBoundary
