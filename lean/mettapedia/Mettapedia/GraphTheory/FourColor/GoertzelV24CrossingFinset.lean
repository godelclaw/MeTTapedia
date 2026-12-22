import Mettapedia.GraphTheory.FourColor.GoertzelV24CubicSmallBoundaryCycle

/-! # Counting crossing edges by oriented darts -/

namespace Mettapedia.GraphTheory.FourColor.GoertzelV24CubicSmallBoundaryCycle
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [decidableAdjacency : DecidableRel G.Adj]

noncomputable section

/-- The exact finite set of graph edges crossing a vertex side. -/
def crossingEdgeFinset (G : SimpleGraph V) (side : V → Prop) :
    Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (EdgeCrossesVertexSide G side)

omit [DecidableEq V] decidableAdjacency in
@[simp]
theorem mem_crossingEdgeFinset_iff (side : V → Prop) (edge : G.edgeSet) :
    edge ∈ crossingEdgeFinset G side ↔
      EdgeCrossesVertexSide G side edge := by
  simp [crossingEdgeFinset]

/-- Orienting a crossing edge from the chosen side to its complement is an
equivalence between crossing edges and outgoing side darts. -/
def crossingSideDartEquivCrossingEdge (side : V → Prop) :
    CrossingSideDart G side ≃
      {edge : G.edgeSet // EdgeCrossesVertexSide G side edge} := by
  classical
  let toCrossing : CrossingSideDart G side →
      {edge : G.edgeSet // EdgeCrossesVertexSide G side edge} :=
    fun dart =>
      ⟨⟨dart.1.edge, dart.1.edge_mem⟩,
        ⟨dart.1.fst, dart.1.snd, Sym2.mem_mk_left dart.1.fst dart.1.snd, Sym2.mem_mk_right dart.1.fst dart.1.snd,
          dart.2.1, dart.2.2⟩⟩
  have hinjective : Function.Injective toCrossing := by
    intro left right heq
    apply crossingSideDart_edge_injective side
    exact congrArg (fun edge => edge.1) heq
  refine Equiv.ofBijective toCrossing ⟨hinjective, ?_⟩
  rintro ⟨edge, left, right, hleftEdge, hrightEdge,
    hleftSide, hrightSide⟩
  have hne : left ≠ right := by
    intro heq
    exact hrightSide (heq ▸ hleftSide)
  have hedgeValue : edge.1 = s(left, right) :=
    sym2_eq_mk_of_mem_of_mem_of_ne hleftEdge hrightEdge hne
  have hadj : G.Adj left right :=
    (SimpleGraph.mem_edgeSet G).1 (by simpa [hedgeValue] using edge.2)
  let dart : CrossingSideDart G side :=
    ⟨⟨(left, right), hadj⟩, hleftSide, hrightSide⟩
  refine ⟨dart, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hedgeValue.symm

/-- The number of exact crossing edges is the number of outgoing side
darts. -/
theorem card_crossingEdgeFinset_eq_card_crossingSideDart
    (side : V → Prop) :
    (crossingEdgeFinset G side).card =
      Fintype.card (CrossingSideDart G side) := by
  classical
  let boundaryEquiv :
      {edge : G.edgeSet // edge ∈ crossingEdgeFinset G side} ≃
        {edge : G.edgeSet // EdgeCrossesVertexSide G side edge} :=
    { toFun := fun edge =>
        ⟨edge.1, (mem_crossingEdgeFinset_iff side edge.1).1 edge.2⟩
      invFun := fun edge =>
        ⟨edge.1, (mem_crossingEdgeFinset_iff side edge.1).2 edge.2⟩
      left_inv := fun edge => by rfl
      right_inv := fun edge => by rfl }
  calc
    (crossingEdgeFinset G side).card =
        Fintype.card {edge : G.edgeSet //
          edge ∈ crossingEdgeFinset G side} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card
        {edge : G.edgeSet // EdgeCrossesVertexSide G side edge} :=
      Fintype.card_congr boundaryEquiv
    _ = Fintype.card (CrossingSideDart G side) :=
      Fintype.card_congr (crossingSideDartEquivCrossingEdge side).symm

end

end Mettapedia.GraphTheory.FourColor.GoertzelV24CubicSmallBoundaryCycle
