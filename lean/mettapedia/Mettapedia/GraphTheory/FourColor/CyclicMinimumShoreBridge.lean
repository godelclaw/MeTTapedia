import Mettapedia.GraphTheory.FourColor.GoertzelV24FourEdgeCutRetainedBridge
import Mettapedia.GraphTheory.FourColor.CyclicMinimumMatching

/-! # Minimum small cubic cyclic cuts have bridge-free shores

The retained-deletion component and cubic tree-counting arguments are
reused from the four-cut development. Minimum cut cardinality replaces
its fixed cyclic-four premise. A matching cut gives at most one original
port at each vertex of a deletion component; a finite cubic tree would
need one additional port. Thus both components behind a hypothetical
shore bridge contain cycles. Minimum cardinality would require too many
disjoint original ports on its two sides.

The theorem retains the actual cut and cycle witnesses, and uses no
colouring or noncolourable-minimality assumption.
-/

namespace Mettapedia.GraphTheory.FourColor.CyclicMinimumShoreBridge

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24DeletedEdgeTrail
open GoertzelV24FourEdgeCutRetainedBridge GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationEdgeBridge GoertzelV24SimpleGraphFaceDualConnectedness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet
local instance graphEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- Any component after deletion of one retained edge contains an actual
ambient cycle. An acyclic component would contradict the matching-port
count, independently of the original cut size. -/
theorem deletion_component_cycle
    (hregular : G.IsRegularOfDegree 3)
    (hcubic : ∀ vertex, (incidentEdgeFinset G vertex).card = 3)
    (cut : SmallCyclicEdgeCut G)
    (minimum : ∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent) :
    HasCycleOnSide G
      (retainedDeleteComponentSide cut removed component) := by
  let side := retainedDeleteComponentSide cut removed component
  let special := retainedDartAmbientEdge cut removed
  by_contra hnoCycle
  have hcount :=
    card_crossingSideDart_eq_card_add_two_of_cubic_of_noCycle
      hregular side
      (retainedDeleteComponentSide_connected cut removed component)
      hnoCycle
  let encode : CrossingSideDart G side →
      Option {vertex : V // side vertex} := fun dart =>
    if hedge : (⟨dart.1.edge, dart.1.edge_mem⟩ : G.edgeSet) = special
    then none
    else some ⟨dart.1.fst, dart.2.1⟩
  have hencode : Function.Injective encode := by
    intro left right heq
    let leftEdge : G.edgeSet := ⟨left.1.edge, left.1.edge_mem⟩
    let rightEdge : G.edgeSet := ⟨right.1.edge, right.1.edge_mem⟩
    by_cases hleftSpecial : leftEdge = special
    · by_cases hrightSpecial : rightEdge = special
      · apply crossingSideDart_edge_injective side
        exact hleftSpecial.trans hrightSpecial.symm
      · simp [encode, leftEdge, rightEdge, hleftSpecial,
          hrightSpecial] at heq
    · by_cases hrightSpecial : rightEdge = special
      · simp [encode, leftEdge, rightEdge, hleftSpecial,
          hrightSpecial] at heq
      · have hvertices : left.1.fst = right.1.fst := by
          have hsubtypes :
              (⟨left.1.fst, left.2.1⟩ : {vertex : V // side vertex}) =
                ⟨right.1.fst, right.2.1⟩ := by
            simpa [encode, leftEdge, rightEdge, hleftSpecial,
              hrightSpecial] using heq
          exact congrArg Subtype.val hsubtypes
        have hleftCut : leftEdge ∈ cut.edgeCut :=
          (retainedDeleteComponentSide_crossingEdge
            cut removed component left).resolve_left hleftSpecial
        have hrightCut : rightEdge ∈ cut.edgeCut :=
          (retainedDeleteComponentSide_crossingEdge
            cut removed component right).resolve_left hrightSpecial
        have hleftIncident : leftEdge ∈
            incidentEdgeFinset G left.1.fst := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left _ _⟩
        have hrightIncident : rightEdge ∈
            incidentEdgeFinset G left.1.fst := by
          rw [hvertices]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left _ _⟩
        have hedges : leftEdge = rightEdge :=
          CyclicMinimumMatching.endpoint_unique hcubic cut minimum left.1.fst
            hleftCut hrightCut hleftIncident hrightIncident
        apply crossingSideDart_edge_injective side
        exact hedges
  have hcardBound := Fintype.card_le_of_injective encode hencode
  have hoptionCard : Fintype.card
      (Option {vertex : V // side vertex}) =
        Nat.card {vertex : V // side vertex} + 1 := by
    rw [Fintype.card_option, Nat.card_eq_fintype_card]
  rw [hoptionCard] at hcardBound
  omega

/-- Neither endpoint pair of an actual retained edge can be separated
inside the shore by deleting that edge. The cut may have three or four
edges; minimum cardinality and actual cycle witnesses are preserved. -/
theorem shore_bridge_free
    (graphData : Data G)
    (hregular : G.IsRegularOfDegree 3)
    (hcubic : ∀ vertex, (incidentEdgeFinset G vertex).card = 3)
    (cut : SmallCyclicEdgeCut G)
    (minimum : ∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card)
    (lower : 3 ≤ cut.edgeCut.card)
    (hambientFree : EdgeBridgeFree graphData.toRotationSystem) :
    ∀ removed : (retainedCutGraph G cut).Dart,
      ((retainedCutGraph G cut).deleteEdges {removed.edge}).Reachable
        removed.fst removed.snd := by
  intro removed
  by_contra hnotReachable
  let retained := retainedCutGraph G cut
  let deleted := retained.deleteEdges {removed.edge}
  let leftComponent := deleted.connectedComponentMk removed.fst
  let rightComponent := deleted.connectedComponentMk removed.snd
  have hcomponents : leftComponent ≠ rightComponent := by
    intro heq
    exact hnotReachable (ConnectedComponent.exact heq)
  let leftSide := retainedDeleteComponentSide cut removed leftComponent
  let rightSide := retainedDeleteComponentSide cut removed rightComponent
  have hleftRoot : leftSide removed.fst.1 := by
    exact ⟨removed.fst.2,
      ConnectedComponent.connectedComponentMk_mem⟩
  have hrightRoot : rightSide removed.snd.1 := by
    exact ⟨removed.snd.2,
      ConnectedComponent.connectedComponentMk_mem⟩
  have hrightNotLeft : ¬ leftSide removed.snd.1 := by
    rintro ⟨_hretained, hrightLeft⟩
    apply hcomponents
    exact ConnectedComponent.eq_of_common_vertex
      hrightLeft ConnectedComponent.connectedComponentMk_mem
  have hleftNotRight : ¬ rightSide removed.fst.1 := by
    rintro ⟨_hretained, hleftRight⟩
    apply hcomponents
    exact ConnectedComponent.eq_of_common_vertex
      ConnectedComponent.connectedComponentMk_mem hleftRight
  have hsidesDisjoint : ∀ vertex, rightSide vertex → ¬ leftSide vertex := by
    intro vertex hright hleft
    rcases hright with ⟨_hrightRetained, hrightComponent⟩
    rcases hleft with ⟨_hleftRetained, hleftComponent⟩
    apply hcomponents
    exact ConnectedComponent.eq_of_common_vertex
      hleftComponent hrightComponent
  have hsidesDisjoint' : ∀ vertex, leftSide vertex → ¬ rightSide vertex := by
    intro vertex hleft hright
    exact hsidesDisjoint vertex hright hleft
  have hleftCycle : HasCycleOnSide G leftSide := by
    exact deletion_component_cycle hregular hcubic cut minimum removed leftComponent
  have hrightCycle : HasCycleOnSide G rightSide := by
    exact deletion_component_cycle hregular hcubic cut minimum removed rightComponent
  let special := retainedDartAmbientEdge cut removed
  let ambientDart : G.Dart :=
    ⟨(removed.fst.1, removed.snd.1), removed.adj⟩
  have hambientEdge : graphData.toRotationSystem.edgeOf ambientDart =
      special := by
    apply Subtype.ext
    rfl
  have hreach := hambientFree ambientDart
  rw [hambientEdge,
    edgeDeletedPrimalGraph_toRotationSystem_eq graphData special] at hreach
  change (G.deleteEdges ({special.1} : Set (Sym2 V))).Reachable
    removed.fst.1 removed.snd.1 at hreach
  rcases hreach with ⟨avoidingWalk⟩
  let ambientWalk : G.Walk removed.fst.1 removed.snd.1 :=
    avoidingWalk.mapLe
      (G.deleteEdges_le ({special.1} : Set (Sym2 V)))
  have hambientEdges : ambientWalk.edges = avoidingWalk.edges :=
    avoidingWalk.edges_mapLe_eq_edges
      (G.deleteEdges_le ({special.1} : Set (Sym2 V)))
  have havoidsSpecial : special.1 ∉ ambientWalk.edges := by
    intro hmem
    have hdeleted := avoidingWalk.edges_subset_edgeSet
      (by simpa [hambientEdges] using hmem)
    simp at hdeleted
  rcases exists_edgeCrossesVertexSide_of_walk_endpoint_sides
      leftSide ambientWalk hleftRoot hrightNotLeft with
    ⟨leftPort, hleftPortWalk, hleftPortCross⟩
  have hleftPortNe : leftPort ≠ special := by
    intro heq
    apply havoidsSpecial
    simpa [heq] using hleftPortWalk
  have hleftPortCut : leftPort ∈ cut.edgeCut :=
    (retainedDeleteComponentSide_crossingEdge_mem
      cut removed leftComponent leftPort hleftPortCross).resolve_left
        hleftPortNe
  rcases exists_edgeCrossesVertexSide_of_walk_endpoint_sides
      rightSide ambientWalk.reverse hrightRoot hleftNotRight with
    ⟨rightPort, hrightPortWalkReverse, hrightPortCross⟩
  have hrightPortWalk : rightPort.1 ∈ ambientWalk.edges := by
    simpa using hrightPortWalkReverse
  have hrightPortNe : rightPort ≠ special := by
    intro heq
    apply havoidsSpecial
    simpa [heq] using hrightPortWalk
  have hrightPortCut : rightPort ∈ cut.edgeCut :=
    (retainedDeleteComponentSide_crossingEdge_mem
      cut removed rightComponent rightPort hrightPortCross).resolve_left
        hrightPortNe
  let leftBoundary :=
    retainedDeleteComponentEdgeCut cut removed leftComponent
  let rightBoundary :=
    retainedDeleteComponentEdgeCut cut removed rightComponent
  have hspecialNotCut : special ∉ cut.edgeCut :=
    retainedDartAmbientEdge_not_mem_cut cut removed
  have hspecialLeftCross : EdgeCrossesVertexSide G leftSide special := by
    refine ⟨removed.fst.1, removed.snd.1, ?_, ?_,
      hleftRoot, hrightNotLeft⟩
    · simp [special, retainedDartAmbientEdge]
    · simp [special, retainedDartAmbientEdge]
  have hspecialRightCross : EdgeCrossesVertexSide G rightSide special := by
    refine ⟨removed.snd.1, removed.fst.1, ?_, ?_,
      hrightRoot, hleftNotRight⟩
    · simp [special, retainedDartAmbientEdge]
    · simp [special, retainedDartAmbientEdge]
  have hspecialLeft : special ∈ leftBoundary :=
    (mem_retainedDeleteComponentEdgeCut_iff
      cut removed leftComponent special).2 hspecialLeftCross
  have hspecialRight : special ∈ rightBoundary :=
    (mem_retainedDeleteComponentEdgeCut_iff
      cut removed rightComponent special).2 hspecialRightCross
  have hleftBoundarySubset :
      leftBoundary ⊆ (insert special cut.edgeCut).erase rightPort := by
    intro edge hedge
    have hcross := (mem_retainedDeleteComponentEdgeCut_iff
      cut removed leftComponent edge).1 hedge
    have hclassified := retainedDeleteComponentSide_crossingEdge_mem
      cut removed leftComponent edge hcross
    have hinsert : edge ∈ insert special cut.edgeCut := by
      rcases hclassified with hedgeSpecial | hedgeCut
      · exact Finset.mem_insert.mpr (Or.inl hedgeSpecial)
      · simp [hedgeCut]
    have hne : edge ≠ rightPort := by
      intro heq
      subst edge
      exact not_crosses_distinct_retainedDeleteComponents
        cut removed hcomponents rightPort hrightPortCut
        hcross hrightPortCross
    exact Finset.mem_erase.mpr ⟨hne, hinsert⟩
  have hrightBoundarySubset :
      rightBoundary ⊆ (insert special cut.edgeCut).erase leftPort := by
    intro edge hedge
    have hcross := (mem_retainedDeleteComponentEdgeCut_iff
      cut removed rightComponent edge).1 hedge
    have hclassified := retainedDeleteComponentSide_crossingEdge_mem
      cut removed rightComponent edge hcross
    have hinsert : edge ∈ insert special cut.edgeCut := by
      rcases hclassified with hedgeSpecial | hedgeCut
      · exact Finset.mem_insert.mpr (Or.inl hedgeSpecial)
      · simp [hedgeCut]
    have hne : edge ≠ leftPort := by
      intro heq
      subst edge
      exact not_crosses_distinct_retainedDeleteComponents
        cut removed hcomponents leftPort hleftPortCut
        hleftPortCross hcross
    exact Finset.mem_erase.mpr ⟨hne, hinsert⟩
  have hinsertCard : (insert special cut.edgeCut).card = cut.edgeCut.card + 1 := by
    simp [hspecialNotCut]
  have hrightPortInsert : rightPort ∈ insert special cut.edgeCut := by
    simp [hrightPortCut]
  have hleftPortInsert : leftPort ∈ insert special cut.edgeCut := by
    simp [hleftPortCut]
  have hleftBoundaryCard : leftBoundary.card ≤ 4 := by
    have hle := Finset.card_le_card hleftBoundarySubset
    rw [Finset.card_erase_of_mem hrightPortInsert, hinsertCard] at hle
    exact le_trans (by omega : leftBoundary.card ≤ cut.edgeCut.card) cut.card_le_four
  have hrightBoundaryCard : rightBoundary.card ≤ 4 := by
    have hle := Finset.card_le_card hrightBoundarySubset
    rw [Finset.card_erase_of_mem hleftPortInsert, hinsertCard] at hle
    exact le_trans (by omega : rightBoundary.card ≤ cut.edgeCut.card) cut.card_le_four
  let leftCyclicCut : SmallCyclicEdgeCut G :=
    { edgeCut := leftBoundary
      side := leftSide
      hcut_eq := fun edge =>
        mem_retainedDeleteComponentEdgeCut_iff
          cut removed leftComponent edge
      hcard_le_four := hleftBoundaryCard
      hinside_cycle := hleftCycle
      houtside_cycle := HasCycleOnSide.mono hsidesDisjoint hrightCycle }
  let rightCyclicCut : SmallCyclicEdgeCut G :=
    { edgeCut := rightBoundary
      side := rightSide
      hcut_eq := fun edge =>
        mem_retainedDeleteComponentEdgeCut_iff
          cut removed rightComponent edge
      hcard_le_four := hrightBoundaryCard
      hinside_cycle := hrightCycle
      houtside_cycle := HasCycleOnSide.mono hsidesDisjoint' hleftCycle }
  have hleftMinimum : cut.edgeCut.card ≤ leftBoundary.card := minimum leftCyclicCut
  have hrightMinimum : cut.edgeCut.card ≤ rightBoundary.card := minimum rightCyclicCut
  let leftPorts := leftBoundary.erase special
  let rightPorts := rightBoundary.erase special
  have hleftPortsSubset : leftPorts ⊆ cut.edgeCut := by
    intro edge hedge
    have hedgeBoundary := (Finset.mem_erase.mp hedge).2
    have hedgeNe := (Finset.mem_erase.mp hedge).1
    have hcross := (mem_retainedDeleteComponentEdgeCut_iff
      cut removed leftComponent edge).1 hedgeBoundary
    exact (retainedDeleteComponentSide_crossingEdge_mem
      cut removed leftComponent edge hcross).resolve_left hedgeNe
  have hrightPortsSubset : rightPorts ⊆ cut.edgeCut := by
    intro edge hedge
    have hedgeBoundary := (Finset.mem_erase.mp hedge).2
    have hedgeNe := (Finset.mem_erase.mp hedge).1
    have hcross := (mem_retainedDeleteComponentEdgeCut_iff
      cut removed rightComponent edge).1 hedgeBoundary
    exact (retainedDeleteComponentSide_crossingEdge_mem
      cut removed rightComponent edge hcross).resolve_left hedgeNe
  have hportsDisjoint : Disjoint leftPorts rightPorts := by
    rw [Finset.disjoint_left]
    intro edge hleft hright
    have hleftCross := (mem_retainedDeleteComponentEdgeCut_iff
      cut removed leftComponent edge).1 (Finset.mem_erase.mp hleft).2
    have hrightCross := (mem_retainedDeleteComponentEdgeCut_iff
      cut removed rightComponent edge).1 (Finset.mem_erase.mp hright).2
    exact not_crosses_distinct_retainedDeleteComponents
      cut removed hcomponents edge (hleftPortsSubset hleft)
      hleftCross hrightCross
  have hleftPortsCard : cut.edgeCut.card ≤ leftPorts.card + 1 := by
    have herase := Finset.card_erase_of_mem hspecialLeft
    change (leftBoundary.erase special).card =
      leftBoundary.card - 1 at herase
    change cut.edgeCut.card ≤ (leftBoundary.erase special).card + 1
    omega
  have hrightPortsCard : cut.edgeCut.card ≤ rightPorts.card + 1 := by
    have herase := Finset.card_erase_of_mem hspecialRight
    change (rightBoundary.erase special).card =
      rightBoundary.card - 1 at herase
    change cut.edgeCut.card ≤ (rightBoundary.erase special).card + 1
    omega
  have hunionSubset : leftPorts ∪ rightPorts ⊆ cut.edgeCut :=
    Finset.union_subset hleftPortsSubset hrightPortsSubset
  have hunionCard := Finset.card_le_card hunionSubset
  rw [Finset.card_union_of_disjoint hportsDisjoint] at hunionCard
  omega

end
end Mettapedia.GraphTheory.FourColor.CyclicMinimumShoreBridge
