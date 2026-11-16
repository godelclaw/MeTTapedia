import MettapediaFourColor.NativeInducedFiveCut
import Mettapedia.GraphTheory.FourColor.GoertzelV24FourEdgeCutRetainedBridge

/-!
# Actual deletion components for an exact cyclic cut

The original retained-deletion definitions and proofs are generalized
from size-at-most-four cuts to exact cuts of arbitrary width. Their
endpoint, edge and component laws never use the width bound. This
supplies the actual component geometry needed at width five.
-/
namespace FourColor.ExactCutComponent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24ThreeEdgeCutMinimality
open GoertzelV24RotationVertexCutProfile

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

/-- The graph induced on the complement side of a cyclic cut. -/
abbrev retainedCutGraph (G : SimpleGraph V) (cut : ExactSizedCyclicEdgeCut G n) :=
  G.induce {vertex | ¬ cut.side vertex}

/-- The ambient graph edge represented by a dart of the retained induced
graph. -/
def retainedDartAmbientEdge
    (cut : ExactSizedCyclicEdgeCut G n) (dart : (retainedCutGraph G cut).Dart) :
    G.edgeSet :=
  ⟨s(dart.fst.1, dart.snd.1), dart.adj⟩

@[simp]
theorem retainedDartAmbientEdge_value
    (cut : ExactSizedCyclicEdgeCut G n) (dart : (retainedCutGraph G cut).Dart) :
    (retainedDartAmbientEdge cut dart : Sym2 V) =
      s(dart.fst.1, dart.snd.1) :=
  rfl

/-- Lift one component of a retained-edge deletion back to an ambient
vertex-side predicate. -/
def retainedDeleteComponentSide
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent) : V → Prop :=
  fun vertex => ∃ hretained : ¬ cut.side vertex,
    (⟨vertex, hretained⟩ : {point : V // ¬ cut.side point}) ∈
      component.supp

theorem retainedDeleteComponentSide_retained
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent)
    {vertex : V}
    (hvertex : retainedDeleteComponentSide cut removed component vertex) :
    ¬ cut.side vertex := by
  exact hvertex.choose

/-- A retained deletion component is connected when viewed as an induced
subgraph of the ambient graph. -/
theorem retainedDeleteComponentSide_connected
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent) :
    (G.induce {vertex |
      retainedDeleteComponentSide cut removed component vertex}).Connected := by
  let source := component.toSimpleGraph
  let target := G.induce {vertex |
    retainedDeleteComponentSide cut removed component vertex}
  let mapVertex : component →
      {vertex : V |
        retainedDeleteComponentSide cut removed component vertex} :=
    fun vertex => ⟨vertex.1.1, ⟨vertex.1.2, vertex.2⟩⟩
  let hom : source →g target :=
    { toFun := mapVertex
      map_rel' := by
        intro left right hadj
        exact hadj.1 }
  let rootSource : component := ⟨component.out, component.out_eq⟩
  letI : Nonempty
      {vertex : V |
        retainedDeleteComponentSide cut removed component vertex} :=
    ⟨mapVertex rootSource⟩
  refine ⟨?_⟩
  intro left right
  rcases left.2 with ⟨hleftRetained, hleftComponent⟩
  rcases right.2 with ⟨hrightRetained, hrightComponent⟩
  let leftSource : component :=
    ⟨⟨left.1, hleftRetained⟩, hleftComponent⟩
  let rightSource : component :=
    ⟨⟨right.1, hrightRetained⟩, hrightComponent⟩
  have hreach := component.connected_toSimpleGraph leftSource rightSource
  have hmapped := hreach.map hom
  change target.Reachable left right
  convert hmapped using 1 <;> apply Subtype.ext <;> rfl

/-- An edge internal to the retained side is not one of the original cut
edges. -/
theorem retainedDartAmbientEdge_not_mem_cut
    (cut : ExactSizedCyclicEdgeCut G n)
    (dart : (retainedCutGraph G cut).Dart) :
    retainedDartAmbientEdge cut dart ∉ cut.edgeCut := by
  intro hedge
  have hcross := (cut.hcut_eq
    (retainedDartAmbientEdge cut dart)).1 hedge
  have hopposite := not_side_iff_of_edgeCrossesVertexSide_of_sym2_eq
    (retainedDartAmbientEdge_value cut dart) hcross
  apply hopposite
  constructor
  · intro hleft
    exact False.elim (dart.fst.2 hleft)
  · intro hright
    exact False.elim (dart.snd.2 hright)

/-- Every ambient edge leaving a component of a retained-edge deletion is
either the deleted retained edge itself or one of the original cut
edges. -/
theorem retainedDeleteComponentSide_crossingEdge
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent)
    (dart : CrossingSideDart G
      (retainedDeleteComponentSide cut removed component)) :
    (⟨dart.1.edge, dart.1.edge_mem⟩ : G.edgeSet) =
        retainedDartAmbientEdge cut removed ∨
      (⟨dart.1.edge, dart.1.edge_mem⟩ : G.edgeSet) ∈ cut.edgeCut := by
  let edge : G.edgeSet := ⟨dart.1.edge, dart.1.edge_mem⟩
  by_cases hfinishDeleted : cut.side dart.1.snd
  · right
    apply (cut.hcut_eq edge).2
    refine ⟨dart.1.snd, dart.1.fst, ?_, ?_, hfinishDeleted, ?_⟩
    · change dart.1.snd ∈ s(dart.1.fst, dart.1.snd)
      simp
    · change dart.1.fst ∈ s(dart.1.fst, dart.1.snd)
      simp
    · exact retainedDeleteComponentSide_retained cut removed component
        dart.2.1
  · by_cases hedge : edge = retainedDartAmbientEdge cut removed
    · exact Or.inl hedge
    · exfalso
      rcases dart.2.1 with ⟨hstartRetained, hstartComponent⟩
      let start : {vertex : V // ¬ cut.side vertex} :=
        ⟨dart.1.fst, hstartRetained⟩
      let finish : {vertex : V // ¬ cut.side vertex} :=
        ⟨dart.1.snd, hfinishDeleted⟩
      have hnotRemoved : s(start, finish) ≠ removed.edge := by
        intro heq
        apply hedge
        apply Subtype.ext
        have hvalue := congrArg
          (Sym2.map (fun vertex : {point : V // ¬ cut.side point} =>
            vertex.1)) heq
        simpa [edge, start, finish, retainedDartAmbientEdge,
          SimpleGraph.Dart.edge, Sym2.map_mk] using hvalue
      have hadj :
          ((retainedCutGraph G cut).deleteEdges {removed.edge}).Adj
            start finish := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨dart.1.adj, ?_⟩
        intro hmem
        exact hnotRemoved (Set.mem_singleton_iff.mp hmem)
      have hfinishComponent : finish ∈ component.supp :=
        component.mem_supp_of_adj_mem_supp hstartComponent hadj
      exact dart.2.2 ⟨hfinishDeleted, hfinishComponent⟩

/-- Edge-level form of the retained-component crossing classification. -/
theorem retainedDeleteComponentSide_crossingEdge_mem
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent)
    (edge : G.edgeSet)
    (hcross : EdgeCrossesVertexSide G
      (retainedDeleteComponentSide cut removed component) edge) :
    edge = retainedDartAmbientEdge cut removed ∨ edge ∈ cut.edgeCut := by
  rcases hcross with
    ⟨start, finish, hstartEdge, hfinishEdge, hstartSide, hfinishSide⟩
  have hne : start ≠ finish := by
    intro heq
    exact hfinishSide (heq ▸ hstartSide)
  have hedgeValue : edge.1 = s(start, finish) :=
    sym2_eq_mk_of_mem_of_mem_of_ne hstartEdge hfinishEdge hne
  have hadj : G.Adj start finish :=
    (SimpleGraph.mem_edgeSet G).1 (by
      simpa [hedgeValue] using edge.2)
  let dart : CrossingSideDart G
      (retainedDeleteComponentSide cut removed component) :=
    ⟨⟨(start, finish), hadj⟩, hstartSide, hfinishSide⟩
  have hclassified := retainedDeleteComponentSide_crossingEdge
    cut removed component dart
  have hdartEdge :
      (⟨dart.1.edge, dart.1.edge_mem⟩ : G.edgeSet) = edge := by
    apply Subtype.ext
    exact hedgeValue.symm
  rw [hdartEdge] at hclassified
  exact hclassified

/-- The exact ambient edge boundary of one retained deletion component. -/
def retainedDeleteComponentEdgeCut
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun edge =>
    EdgeCrossesVertexSide G
      (retainedDeleteComponentSide cut removed component) edge

@[simp]
theorem mem_retainedDeleteComponentEdgeCut_iff
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent)
    (edge : G.edgeSet) :
    edge ∈ retainedDeleteComponentEdgeCut cut removed component ↔
      EdgeCrossesVertexSide G
        (retainedDeleteComponentSide cut removed component) edge := by
  simp [retainedDeleteComponentEdgeCut]

/-- One original cut edge cannot cross two distinct retained deletion
components: its retained endpoint is unique. -/
theorem not_crosses_distinct_retainedDeleteComponents
    (cut : ExactSizedCyclicEdgeCut G n)
    (removed : (retainedCutGraph G cut).Dart)
    {first second : ((retainedCutGraph G cut).deleteEdges
      {removed.edge}).ConnectedComponent}
    (hcomponents : first ≠ second)
    (edge : G.edgeSet) (hedgeCut : edge ∈ cut.edgeCut)
    (hfirst : EdgeCrossesVertexSide G
      (retainedDeleteComponentSide cut removed first) edge)
    (hsecond : EdgeCrossesVertexSide G
      (retainedDeleteComponentSide cut removed second) edge) : False := by
  rcases hfirst with
    ⟨firstVertex, firstOutside, hfirstEdge, _hfirstOutsideEdge,
      hfirstSide, _hfirstOutside⟩
  rcases hsecond with
    ⟨secondVertex, secondOutside, hsecondEdge, _hsecondOutsideEdge,
      hsecondSide, _hsecondOutside⟩
  rcases hfirstSide with ⟨hfirstRetained, hfirstComponent⟩
  rcases hsecondSide with ⟨hsecondRetained, hsecondComponent⟩
  have hvertices : firstVertex ≠ secondVertex := by
    intro heq
    subst secondVertex
    apply hcomponents
    exact ConnectedComponent.eq_of_common_vertex
      hfirstComponent hsecondComponent
  have hedgeValue : edge.1 = s(firstVertex, secondVertex) :=
    sym2_eq_mk_of_mem_of_mem_of_ne
      hfirstEdge hsecondEdge hvertices
  have hcutCross := (cut.hcut_eq edge).1 hedgeCut
  have hopposite := not_side_iff_of_edgeCrossesVertexSide_of_sym2_eq
    hedgeValue hcutCross
  apply hopposite
  constructor
  · intro hfirstDeleted
    exact False.elim (hfirstRetained hfirstDeleted)
  · intro hsecondDeleted
    exact False.elim (hsecondRetained hsecondDeleted)

end
end FourColor.ExactCutComponent
