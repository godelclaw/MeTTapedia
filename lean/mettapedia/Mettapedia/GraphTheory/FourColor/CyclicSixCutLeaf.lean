import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixConnectivity
import Mettapedia.GraphTheory.FourColor.CyclicFiveBoundary
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Removing a leaf from a cyclic six-edge shore

An induced leaf in a cubic shore trades two outgoing edges for its one
retained edge. A six-edge boundary therefore becomes a five-edge boundary.
The leaf lies on no cycle. In a vertex-minimal counterexample, the five-cut
classification forces the remaining shore to be exactly a pentagonal cycle.
-/

namespace Mettapedia.GraphTheory.FourColor.CyclicSixCutLeaf

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24MinimalFaceSize
open GoertzelV24CubicFourEdgeConnectedSides
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Ambient edges retained entirely in the selected vertex set. -/
def internalEdges (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ A

theorem internalEdges_card (A : Finset V) :
    (internalEdges (G := G) A).card = (G.induce (↑A : Set V)).edgeFinset.card :=
  G.card_filter_edgeFinset_toFinset_subset A

theorem internalEdges_natCard (A : Finset V) :
    Nat.card (G.induce {u | u ∈ A}).edgeSet = (internalEdges (G := G) A).card := by
  change Nat.card (G.induce (↑A : Set V)).edgeSet = _
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet]
  exact (internalEdges_card A).symm

/-- An induced leaf contributes exactly one internal edge. -/
theorem internalEdges_erase (A : Finset V) (v : V) (hv : v ∈ A)
    (leaf : (G.neighborFinset v ∩ A).card = 1) :
    (internalEdges (G := G) (A.erase v)).card + 1 =
      (internalEdges (G := G) A).card := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp leaf
  have hwmem : w ∈ G.neighborFinset v ∩ A := by rw [hw]; simp
  obtain ⟨hwadj, hwA⟩ := Finset.mem_inter.mp hwmem
  rw [mem_neighborFinset] at hwadj
  have unique (u : V) (adj : G.Adj v u) (hu : u ∈ A) : u = w := by
    have mem : u ∈ G.neighborFinset v ∩ A := by simpa using And.intro adj hu
    rw [hw] at mem
    exact Finset.mem_singleton.mp mem
  have hnot : s(v,w) ∉ internalEdges (G := G) (A.erase v) := by
    intro h
    have subset := (Finset.mem_filter.mp h).2
    exact (Finset.mem_erase.mp (subset (by simp))).1 rfl
  have edges : internalEdges (G := G) A =
      insert s(v,w) (internalEdges (G := G) (A.erase v)) := by
    ext e
    refine Sym2.inductionOn e ?_
    intro x y
    simp only [internalEdges, Finset.mem_filter, mem_edgeFinset, Sym2.toFinset_mk_eq,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨adj, hx, hy⟩
      by_cases hxv : x = v
      · subst x
        exact Or.inl (congrArg (fun t => s(v,t)) (unique y adj hy))
      by_cases hyv : y = v
      · subst y
        have equal : x = w := unique x adj.symm hx
        subst x
        exact Or.inl (Sym2.eq_swap)
      exact Or.inr ⟨adj, ⟨hxv,hx⟩, ⟨hyv,hy⟩⟩
    · rintro (equal | ⟨adj, hx, hy⟩)
      · rcases Sym2.eq_iff.mp equal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨hwadj,hv,hwA⟩
        · exact ⟨hwadj.symm,hwA,hv⟩
      · exact ⟨adj,hx.2,hy.2⟩
  rw [edges,Finset.card_insert_of_notMem hnot]

/-- The cubic boundary identity after deleting one induced leaf. -/
theorem crossing_erase_add_one (regular : G.IsRegularOfDegree 3)
    (A : Finset V) (v : V) (hv : v ∈ A)
    (leaf : (G.neighborFinset v ∩ A).card = 1) :
    (crossingEdgeFinset G (fun u => u ∈ A.erase v)).card + 1 =
      (crossingEdgeFinset G (fun u => u ∈ A)).card := by
  have before := GoertzelV24MinimalTriangleFree.card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (G := G) (fun u => (degree_instance_independent u _ _).trans (regular u))
    (fun u => u ∈ A)
  have after := GoertzelV24MinimalTriangleFree.card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (G := G) (fun u => (degree_instance_independent u _ _).trans (regular u))
    (fun u => u ∈ A.erase v)
  have erased := internalEdges_erase A v hv leaf
  rw [internalEdges_natCard] at before after
  have cardBefore : Fintype.card {u : V // u ∈ A} = A.card := Fintype.card_coe A
  have cardAfter : Fintype.card {u : V // u ∈ A.erase v} = (A.erase v).card :=
    Fintype.card_coe (A.erase v)
  rw [Nat.card_eq_fintype_card,cardBefore] at before
  rw [Nat.card_eq_fintype_card,cardAfter] at after
  have cardErase := Finset.card_erase_add_one hv
  omega

omit [DecidableRel G.Adj] in
/-- A cycle cannot pass through an induced leaf of its containing shore. -/
theorem cycle_avoids_leaf (A : Finset V) (v : V)
    (leaf : (G.neighborFinset v ∩ A).card = 1)
    {root : V} (cycle : G.Walk root root) (simple : cycle.IsCycle)
    (contained : ∀ u, u ∈ cycle.support → u ∈ A) : v ∉ cycle.support := by
  intro member
  have subset : cycle.toSubgraph.neighborSet v ⊆
      (↑(G.neighborFinset v ∩ A) : Set V) := by
    intro u adj
    apply Finset.mem_inter.mpr
    refine ⟨?_, contained u ?_⟩
    · simpa using (cycle.toSubgraph.neighborSet_subset v adj)
    · exact cycle.mem_verts_toSubgraph.mp (cycle.toSubgraph.neighborSet_subset_verts v adj)
  have lower := Set.ncard_le_ncard subset (Finset.finite_toSet _)
  rw [simple.ncard_neighborSet_toSubgraph_eq_two member,Set.ncard_coe_finset,leaf] at lower
  omega

omit [DecidableRel G.Adj] in
theorem cycle_survives_leaf (A : Finset V) (v : V)
    (leaf : (G.neighborFinset v ∩ A).card = 1)
    (cyclic : HasCycleOnSide G (fun u => u ∈ A)) :
    HasCycleOnSide G (fun u => u ∈ A.erase v) := by
  obtain ⟨root,hroot,cycle,simple,contained⟩ := cyclic
  have avoids := cycle_avoids_leaf A v leaf cycle simple contained
  refine ⟨root,?_,cycle,simple,?_⟩
  · exact Finset.mem_erase.mpr ⟨fun same => avoids (same ▸ cycle.start_mem_support),hroot⟩
  · intro u member
    exact Finset.mem_erase.mpr ⟨fun same => avoids (same ▸ member),contained u member⟩

/-- The five-cut classification gives a sharp exceptional shape for a
cyclic six-edge shore with a leaf: it is a pentagon with one attached leaf.
The large complement need not be given a cycle witness. Cubic forest
counting supplies that witness after the leaf is moved across the cut. -/
theorem six_cut_leaf
    (data : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample data)
    (A : Finset V) (v : V) (hv : v ∈ A)
    (leaf : (G.neighborFinset v ∩ A).card = 1)
    (cutSix : (crossingEdgeFinset G (fun u => u ∈ A)).card = 6)
    (cyclic : HasCycleOnSide G (fun u => u ∈ A))
    (outside : 7 ≤ Aᶜ.card) :
    A.card = 6 ∧ HasPentagonalCycleShore G (fun u => u ∈ A.erase v) := by
  have regular : G.IsRegularOfDegree 3 := by
    have backed := data.toRotationSystem_isCubic_iff.mp minimal.spherical.cubic
    intro u
    exact (degree_instance_independent u _ _).trans (backed u)
  have afterFive : (crossingEdgeFinset G (fun u => u ∈ A.erase v)).card = 5 := by
    have step := crossing_erase_add_one regular A v hv leaf
    omega
  have afterCycle := cycle_survives_leaf A v leaf cyclic
  have selectedCard : Fintype.card {u : V // u ∈ A.erase v} = (A.erase v).card :=
    Fintype.card_coe _
  have partition := Fintype.card_subtype_compl (fun u => u ∈ A.erase v)
  rw [selectedCard] at partition
  have erasedCard := Finset.card_erase_add_one hv
  have complementCard := Finset.card_compl A
  have outsideSize : 7 ≤ Fintype.card {u : V // u ∉ A.erase v} := by omega
  have complementCross : Fintype.card (CrossingSideDart G (fun u => u ∉ A.erase v)) = 5 := by
    rw [← card_crossingEdgeFinset_eq_card_crossingSideDart,crossingEdgeFinset_compl]
    exact afterFive
  have complementCycle := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two regular
    (fun u => u ∉ A.erase v) (Fintype.card_pos_iff.mp (by omega))
    (by rw [complementCross]; omega)
  let cut : ExactSizedCyclicEdgeCut G 5 := {
    edgeCut := crossingEdgeFinset G (fun u => u ∈ A.erase v)
    side := fun u => u ∈ A.erase v
    hcut_eq := mem_crossingEdgeFinset_iff _
    hcard_eq := afterFive
    hinside_cycle := afterCycle
    houtside_cycle := complementCycle }
  have small := FiveCutSplice.exactCyclicFiveEdgeCut_has_small_shore_of_vertexMinimalTaitCounterexample
    data minimal cut
  have smallSelected : (A.erase v).card ≤ 5 := by
    rcases small with inside | other
    · simpa only [exactCutVertexSide,cut,Finset.filter_mem_eq_inter,Finset.univ_inter] using inside
    · have otherCard : (exactCutVertexSide cut.compl).card =
          Fintype.card {u : V // u ∉ A.erase v} := by
        simp [exactCutVertexSide,ExactSizedCyclicEdgeCut.compl,cut,Fintype.card_subtype]
      rw [otherCard] at other
      omega
  have lower := five_le_card_vertexSide_of_hasCycleOnSide_of_vertexMinimalTaitCounterexample
    data minimal (fun u => u ∈ A.erase v) afterCycle
  have exactFive : (A.erase v).card = 5 := by
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at lower
    omega
  refine ⟨by omega,?_⟩
  exact hasPentagonalCycleShore_of_hasCycleOnSide_of_card_le_five data minimal
    (fun u => u ∈ A.erase v) afterCycle
    (by simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using smallSelected)

/-- A larger cyclic six-edge shore has no induced leaf when its complement
has at least seven vertices. -/
theorem no_leaf_of_seven_le
    (data : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample data)
    (A : Finset V) (large : 7 ≤ A.card)
    (cutSix : (crossingEdgeFinset G (fun u => u ∈ A)).card = 6)
    (cyclic : HasCycleOnSide G (fun u => u ∈ A))
    (outside : 7 ≤ Aᶜ.card) (v : V) (hv : v ∈ A) :
    (G.neighborFinset v ∩ A).card ≠ 1 := by
  intro leaf
  have shape := six_cut_leaf data minimal A v hv leaf cutSix cyclic outside
  omega

end
end Mettapedia.GraphTheory.FourColor.CyclicSixCutLeaf
