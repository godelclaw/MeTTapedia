import MettapediaFourColor.SourceRegionSixBoundary

/-!
# A ten-deficit source region has an exact seven-edge frontier or colours the source

Facial Euler rank bounds the dual cut by seven. A five-edge alternative
colours the original source by the closed shore reconstruction. Parity
then forces seven and proves that every internal edge meets a wholly
internal triangle. The literal frontier has at most seven vertices.
-/
namespace FourColor.SourceRegionSevenBoundary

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
  (many : 8 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 10 = 3 * Nat.card {v // side v})

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "F" => SourceRegionEuler.faces rotation side
local notation "B" => SourceRegionFrontier.boundary rotation side
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees inside outside many opposite tight in
theorem colourable_or_count : G.Colorable 4 ∨
    (crossingEdgeFinset H (fun f => f ∈ F)).card = 7 ∧
      (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet := by
  have rank := SourceRegionEuler.exact_rank rotation sphere side inside outside
  have incidence := twice_regionEdges_card_eq_three_vertices_add_crossingEdges N
    (native_geometry rotation sphere).spherical.cubic F
  have mapped := congrArg Finset.card
    (SourceRegionDualBoundary.cut_edges_map rotation sphere (NativeFiveSixDual.low degrees) F)
  rw [Finset.card_map] at mapped
  have upper := SourceRegionDualBoundary.incident_edges_le rotation sphere side
  have width : (crossingEdgeFinset H (fun f => f ∈ F)).card ≤ 7 := by omega
  have chosen : 7 ≤ (F).card := by omega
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
  by_cases five : (crossingEdgeFinset H selected).card = 5
  · have reverse :=
      GoertzelV24CubicFourEdgeConnectedSides.crossingEdgeFinset_compl (G := H) selected
    have reverseCount := card_crossingEdgeFinset_eq_card_crossingSideDart
      (G := H) (fun f => ¬ selected f)
    have reverseNat : Nat.card (CrossingSideDart H (fun f => ¬ selected f)) =
        (crossingEdgeFinset H selected).card := by
      rw [← reverse]
      simpa only [← Nat.card_eq_fintype_card] using reverseCount.symm
    have rightCycle : HasCycleOnSide H (fun f => ¬ selected f) :=
      CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
        (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) _
        (Fintype.card_pos_iff.mp (by
          rw [← Nat.card_eq_fintype_card]
          change 0 < Nat.card {f // ¬ selected f}
          omega))
        (by
          simp only [← Nat.card_eq_fintype_card]
          rw [reverseNat,five]
          omega)
    let cut : ExactSizedCyclicEdgeCut H 5 := {
      edgeCut := crossingEdgeFinset H selected,side := selected,
      hcut_eq := mem_crossingEdgeFinset_iff selected,hcard_eq := five,
      hinside_cycle := leftCycle,houtside_cycle := rightCycle }
    exact Or.inl (NativeFivePortSourceColouring.colourable_of_cut rotation sphere degrees cut
      (by
        change 6 ≤ Nat.card {f // selected f}
        rw [chosenCard]
        omega) otherMany)
  · apply Or.inr
    change (crossingEdgeFinset H selected).card = 7 ∧ _
    change 5 ≤ (crossingEdgeFinset H selected).card at lower
    dsimp only [selected] at five lower ⊢
    omega

omit degrees inside outside many opposite tight in
include sphere in
theorem covered_of_count
    (equal : (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet)
    (u v : V) (first : side u) (second : side v) (edge : G.Adj u v) :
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
  have imageCard := Finset.card_image_of_injective (vertexSetRegionEdges N F)
    (show Function.Injective (Subtype.val : G.edgeSet → Sym2 V) from Subtype.val_injective)
  have same : (vertexSetRegionEdges N F).image Subtype.val = graphEdgesAllOnSide G side := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [imageCard,card_graphEdgesAllOnSide_eq_card_inducedEdgeSet]
    simpa only [Nat.card_eq_fintype_card] using equal.ge
  have member : s(u,v) ∈ graphEdgesAllOnSide G side :=
    (mem_graphEdgesAllOnSide_iff G side _).mpr
      ⟨edge,fun w inside => by rcases Sym2.mem_iff.mp inside with rfl | rfl <;> assumption⟩
  rw [← same] at member
  obtain ⟨a,incident,raw⟩ := Finset.mem_image.mp member
  have sameEdge : a = (⟨s(u,v),edge⟩ : G.edgeSet) := Subtype.ext raw
  obtain ⟨face,onEdge,pure⟩ := (mem_vertexSetRegionEdges_iff N F a).mp incident
  refine ⟨face,pure,?_⟩
  rw [← sameEdge]
  exact (ActualDualRotation.mem_dual_endpoints R (two rotation sphere) a face).mp onEdge

private theorem face_at_vertex {u v : V} (edge : G.Adj u v) (f : OrbitFace R)
    (member : (⟨s(u, v), edge⟩ : G.edgeSet) ∈ orbitFaceBoundary R f) :
    ∃ d : G.Dart, d.fst = u ∧ dartOrbitFace R d = f := by
  obtain ⟨d,onFace,onEdge⟩ := (mem_orbitFaceBoundary_iff R f _).mp member
  have face := (mem_orbitFaceDarts_iff R f d).mp onFace
  have raw := congrArg Subtype.val onEdge
  change d.edge = s(u,v) at raw
  have endpoint : u ∈ d.edge := by rw [raw]; exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp endpoint with first | second
  · exact ⟨d,first.symm,face⟩
  · exact ⟨(R).phi d,((R).vert_rho _).trans second.symm,
      (dartOrbitFace_phi_eq R d).trans face⟩

omit degrees outside opposite tight in
include sphere inside many in
theorem interior_closed
    (equal : (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet)
    (u : V) (member : SourceRegionFrontier.interior rotation side u)
    (v : V) (edge : G.Adj u v) : side v := by
  by_contra absent
  let : Nontrivial {v | side v} := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    change 1 < Nat.card {v // side v}
    omega)
  obtain ⟨w,within⟩ := inside.preconnected.exists_adj_of_nontrivial ⟨u,member.1⟩
  obtain ⟨f,pure,covered⟩ := covered_of_count rotation sphere side equal u w.val
    member.1 w.property within
  obtain ⟨d,atVertex,onFace⟩ := face_at_vertex rotation within f covered
  let e : G.Dart := ⟨(u,v),edge⟩
  have notPure : dartOrbitFace R e ∉ F := by
    intro selected
    have all := (mem_orbitFacesAllOnSide_iff R side _).mp selected
    have after : (R).phi e ∈ orbitFaceDarts R (dartOrbitFace R e) :=
      (mem_orbitFaceDarts_iff R _ _).mpr (dartOrbitFace_phi_eq R e)
    have atNext : ((R).phi e).fst = v := (R).vert_rho _
    exact absent (atNext ▸ all _ after)
  exact member.2 (SourceFaceFrontier.mixed_mem rotation sphere F u
    ⟨d,atVertex,onFace ▸ pure⟩ ⟨e,rfl,notPure⟩)

omit inside outside many opposite tight in
include sphere degrees in
theorem boundary_bounds (count : (crossingEdgeFinset H (fun f => f ∈ F)).card = 7) :
    (B).card ≤ 7 ∧ 7 ≤ Nat.card (G.induce (B : Set V)).edgeSet := by
  have bound := SourceFaceFrontier.vertices_card rotation sphere (NativeFiveSixDual.low degrees) F
  rw [count] at bound
  have edges := SourceRegionFrontier.boundary_edges rotation sphere side
  rw [SourceFaceFrontier.exits_card rotation sphere (NativeFiveSixDual.low degrees),count] at edges
  exact ⟨bound,edges⟩

end
end FourColor.SourceRegionSevenBoundary
