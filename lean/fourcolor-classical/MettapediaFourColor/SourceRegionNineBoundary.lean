import MettapediaFourColor.SourceRegionEightBoundary

/-!
# A twelve-deficit source region supplies a nine-frontier, a bridge or a colouring

Cubic incidence leaves cut sizes five, seven and nine. The actual
nontrivial cyclic-five cut colours the source. Size nine covers all
induced internal edges; size seven leaves an uncovered edge and hence
an actual induced bridge. No boundary state or repair is assumed.
-/
namespace FourColor.SourceRegionNineBoundary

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
  (many : 10 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 12 = 3 * Nat.card {v // side v})

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "F" => SourceRegionEuler.faces rotation side
local notation "B" => SourceRegionFrontier.boundary rotation side
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees inside outside many opposite tight in
theorem colourable_or_frontier : G.Colorable 4 ∨
    ((crossingEdgeFinset H (fun f => f ∈ F)).card = 9 ∧
      (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet) ∨
    ∃ edge : (G.induce {v | side v}).edgeSet,
      (G.induce {v | side v}).IsBridge edge.val := by
  have rank := SourceRegionEuler.exact_rank rotation sphere side inside outside
  have incidence := twice_regionEdges_card_eq_three_vertices_add_crossingEdges N
    (native_geometry rotation sphere).spherical.cubic F
  have mapped := congrArg Finset.card
    (SourceRegionDualBoundary.cut_edges_map rotation sphere (NativeFiveSixDual.low degrees) F)
  rw [Finset.card_map] at mapped
  have upper := SourceRegionDualBoundary.incident_edges_le rotation sphere side
  have width : (crossingEdgeFinset H (fun f => f ∈ F)).card ≤ 9 := by omega
  have chosen : 9 ≤ (F).card := by omega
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
    by_cases nine : (crossingEdgeFinset H selected).card = 9
    · apply Or.inl
      dsimp only [selected] at nine lower ⊢
      omega
    · apply Or.inr
      have short : (vertexSetRegionEdges N F).card <
          Nat.card (G.induce {v | side v}).edgeSet := by
        dsimp only [selected] at five nine lower
        omega
      by_contra absent
      have each (edge : (G.induce {v | side v}).edgeSet) :
          ∃ f : PureSideFace rotation side,
            inducedSideEdgeEmbedding G side edge ∈ orbitFaceBoundary R f.val := by
        by_contra missing
        push Not at missing
        exact absent ⟨edge,SourceRegionBridge.of_uncovered rotation sphere side inside outside edge
          missing⟩
      let embed : (G.induce {v | side v}).edgeSet →
          {e : G.edgeSet // e ∈ vertexSetRegionEdges N F} :=
        fun edge =>
          ⟨inducedSideEdgeEmbedding G side edge,
            (mem_vertexSetRegionEdges_iff N F _).mpr
              ⟨(each edge).choose.val,
                (ActualDualRotation.mem_dual_endpoints R (two rotation sphere) _ _).mpr
                  (each edge).choose_spec,
                (mem_orbitFacesAllOnSide_iff R side _).mpr (each edge).choose.property⟩⟩
      have injective : Function.Injective embed := by
        intro a b same
        apply (inducedSideEdgeEmbedding G side).injective
        exact congrArg (fun e : {e : G.edgeSet // e ∈ vertexSetRegionEdges N F} => e.val) same
      have bound := Nat.card_le_card_of_injective embed injective
      have target : Nat.card {e : G.edgeSet // e ∈ vertexSetRegionEdges N F} =
          (vertexSetRegionEdges N F).card := by
        simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
      rw [target] at bound
      omega

end
end FourColor.SourceRegionNineBoundary
