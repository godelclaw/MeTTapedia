import Mathlib
import Mettapedia.GraphTheory.FiniteDegree

/-!
# Actual paths in components of degree at most two

A longest path in a finite graph of maximum degree two has no edge leaving
its support. In a connected component it therefore visits every vertex.
For an acyclic graph these paths provide the nonbranching transport routes.
-/

namespace FourColor.DegreeTwoPathComponents

open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (degrees : ∀ v, G.degree v ≤ 2)

include degrees

theorem maximal_path_closed {u v : V} (p : G.Walk u v) (path : p.IsPath)
    (longest : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    {x y : V} (inside : x ∈ p.support) (adjacent : G.Adj x y) : y ∈ p.support := by
  by_contra outside
  obtain ⟨i, position, bound⟩ := p.mem_support_iff_exists_getVert.mp inside
  subst x
  by_cases first : i = 0
  · subst i
    simp only [Walk.getVert_zero] at adjacent
    have longer := longest y v (p.cons adjacent.symm) (path.cons outside)
    simp at longer
  by_cases last : i = p.length
  · subst i
    simp only [Walk.getVert_length] at adjacent
    have longer := longest u y (p.concat adjacent) (path.concat outside adjacent)
    simp at longer
  have internal : i < p.length := by omega
  have full : p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
    rw [path.ncard_neighborSet_toSubgraph_internal_eq_two first internal,
      Set.ncard_eq_toFinset_card']
    exact degrees _
  have neighbour : y ∈ p.toSubgraph.neighborSet (p.getVert i) := by
    rw [full]
    exact adjacent
  exact outside (p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts _ neighbour))

/-- No path or decomposition is supplied as an input. -/
theorem connected_path (connected : G.Connected) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w, w ∈ p.support := by
  let _ : Nonempty V := connected.nonempty
  obtain ⟨u, v, p, path, longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u, v, p, path, ?_⟩
  intro w
  obtain ⟨q⟩ := connected u w
  have follow {a b : V} (q : G.Walk a b) : a ∈ p.support → b ∈ p.support := by
    induction q with
    | nil => exact id
    | @cons a b c adjacent tail ih =>
      intro ha
      exact ih (maximal_path_closed G degrees p path longest ha adjacent)
  exact follow q p.start_mem_support

omit degrees in
theorem component_degree (c : G.ConnectedComponent) (v : c) :
    c.toSimpleGraph.degree v = G.degree v.val := by
  have same := G.degree_induce_of_neighborSet_subset (v := v)
    (fun _ h => c.mem_supp_of_adj_mem_supp v.property h)
  exact (c.toSimpleGraph.degree_instance_independent v _ _).trans same

/-- Each actual component supplies its whole path, including its endpoints. -/
theorem component_path (c : G.ConnectedComponent) :
    ∃ (u v : c) (p : c.toSimpleGraph.Walk u v), p.IsPath ∧ ∀ w, w ∈ p.support := by
  apply connected_path c.toSimpleGraph
  · intro v
    rw [component_degree G]
    exact degrees v.val
  · exact c.connected_toSimpleGraph

omit degrees in
/-- A spanning path in a forest has genuine degree-one endpoints. -/
theorem endpoint_degree_one (acyclic : G.IsAcyclic) {u v : V}
    (p : G.Walk u v) (path : p.IsPath) (all : ∀ w, w ∈ p.support)
    (nonempty : ¬ p.Nil) : G.degree u = 1 ∧ G.degree v = 1 := by
  constructor
  · rw [G.degree_eq_one_iff_existsUnique_adj]
    exact ⟨p.snd, p.adj_snd nonempty, fun w adjacent =>
      acyclic.eq_snd_of_adj_start path adjacent (all w)⟩
  · rw [G.degree_eq_one_iff_existsUnique_adj]
    exact ⟨p.penultimate, (p.adj_penultimate nonempty).symm, fun w adjacent =>
      acyclic.eq_penultimate_of_adj_end path adjacent (all w)⟩

/-- A component's spanning path accounts for every edge; no unused chord
remains outside its ordered transport route. -/
theorem spanning_path_edges (acyclic : G.IsAcyclic) {u v : V}
    (p : G.Walk u v) (path : p.IsPath) (all : ∀ w, w ∈ p.support)
    {a b : V} (adjacent : G.Adj a b) : s(a, b) ∈ p.edges := by
  have nonempty : ¬ p.Nil := by
    intro empty
    have allEq (x : V) : x = u := by simpa [Walk.nil_iff_support_eq.mp empty] using all x
    exact adjacent.ne ((allEq a).trans (allEq b).symm)
  obtain ⟨i, position, bound⟩ := p.mem_support_iff_exists_getVert.mp (all a)
  subst a
  by_cases first : i = 0
  · subst i
    simp only [Walk.getVert_zero] at adjacent ⊢
    have same := acyclic.eq_snd_of_adj_start path adjacent (all b)
    rw [same]
    exact Walk.adj_toSubgraph_iff_mem_edges.mp (p.toSubgraph_adj_snd nonempty)
  by_cases last : i = p.length
  · subst i
    simp only [Walk.getVert_length] at adjacent ⊢
    have same := acyclic.eq_penultimate_of_adj_end path adjacent (all b)
    rw [same]
    exact Walk.adj_toSubgraph_iff_mem_edges.mp (p.toSubgraph_adj_penultimate nonempty).symm
  have internal : i < p.length := by omega
  have full : p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
    rw [path.ncard_neighborSet_toSubgraph_internal_eq_two first internal,
      Set.ncard_eq_toFinset_card']
    exact degrees _
  apply Walk.adj_toSubgraph_iff_mem_edges.mp
  change b ∈ p.toSubgraph.neighborSet (p.getVert i)
  rw [full]
  exact adjacent

end
end FourColor.DegreeTwoPathComponents
