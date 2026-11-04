import MettapediaFourColor.MinimumParityEdges

/-!
# The selected parity edges form an actual forest

Closed trails have even incidence at every vertex. Removing one from a
minimum parity selection would strictly reduce its size. The graph built
from the selected edges is therefore acyclic, with its literal incidence
counts equal to the selection counts.
-/

namespace FourColor.MinimumParityEdges

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  {S : Finset (Sym2 V)} (minimum : IsMinimum G S)

def graph (S : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

include minimum

theorem graph_edges : (graph S).edgeFinset = S := by
  ext e
  simp only [graph, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨And.left, fun h => ⟨h, G.not_isDiag_of_mem_edgeFinset (minimum.1 h)⟩⟩

theorem graph_le : graph S ≤ G := by
  intro v w h
  have selected : s(v, w) ∈ S := h.1
  simpa using minimum.1 selected

theorem graph_degree (v : V) : (graph S).degree v = (incidence S v).card := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.incidenceFinset_eq_filter, graph_edges G minimum]
  rfl

theorem graph_acyclic : (graph S).IsAcyclic := by
  intro u p cycle
  let T := cycle.isTrail.edgesFinset
  have sub : T ⊆ S := by
    intro e he
    rw [← graph_edges G minimum]
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have even (v : V) : (incidence T v).card % 2 = 0 := by
    have h := (cycle.isTrail.even_countP_edges_iff v).mpr (by simp)
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter] at h
    exact Nat.even_iff.mp h
  have empty := no_even_subset G minimum T sub even
  cases p with
  | nil => exact cycle.ne_nil rfl
  | @cons _ w _ adjacent p =>
    have member : s(u, w) ∈ T := by simp [T]
    rw [empty] at member
    exact Finset.notMem_empty _ member

end
end FourColor.MinimumParityEdges
