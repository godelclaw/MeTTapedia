import Mettapedia.GraphTheory.FourColor.CyclicEdgeCut
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Three-vertex connectivity supplies the first cyclic-cut lower bound

Choose the endpoint on one side of each cut edge. At most two cut edges
would then yield at most two removed vertices. The cycle on that side
has a surviving vertex, and the opposite cycle has a surviving root.
Connectivity after vertex deletion gives a path between them, but its
first crossing would meet one of the removed endpoints. This argument
uses no colouring, planar embedding or minimal counterexample.
-/

namespace Mettapedia.GraphTheory.FourColor.ThreeVertexCyclicCuts

open _root_.SimpleGraph

noncomputable section
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}

/-- A simple cycle has a vertex outside any set of at most two vertices. -/
theorem cycle_survives_two {root : V} (p : G.Walk root root) (cycle : p.IsCycle)
    (removed : Finset V) (small : removed.card ≤ 2) :
    ∃ v, v ∈ p.support ∧ v ∉ removed := by
  have length := cycle.three_le_length
  have ne12 : p.getVert 1 ≠ p.getVert 2 := by
    intro equal
    have := cycle.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) equal
    omega
  have ne13 : p.getVert 1 ≠ p.getVert 3 := by
    intro equal
    have := cycle.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) equal
    omega
  have ne23 : p.getVert 2 ≠ p.getVert 3 := by
    intro equal
    have := cycle.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) equal
    omega
  by_contra absent
  have all : ∀ v, v ∈ p.support → v ∈ removed := by
    intro v member
    by_contra outside
    exact absent ⟨v, member, outside⟩
  have subset : ({p.getVert 1, p.getVert 2, p.getVert 3} : Finset V) ⊆ removed := by
    intro v member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl <;> exact all _ (p.getVert_mem_support _)
  have bound := Finset.card_le_card subset
  have card : ({p.getVert 1, p.getVert 2, p.getVert 3} : Finset V).card = 3 := by
    simp [ne12, ne13, ne23]
  rw [card] at bound
  omega

/-- Connectivity after deleting at most two vertices excludes cyclic
edge cuts of cardinality zero, one or two. The actual inside endpoints,
cycle witnesses and surviving path are retained in the argument. -/
theorem cyclic_three
    (connected : ∀ removed : Finset V, removed.card ≤ 2 →
      (G.induce {v | v ∉ removed}).Connected) :
    CyclicEdgeConnectivityAtLeast G 3 := by
  classical
  intro cut
  by_contra large
  have small : cut.edgeCut.card ≤ 2 := by omega
  choose inner outer innerEdge outerEdge innerSide outerSide using
    (fun e : {e : G.edgeSet // e ∈ cut.edgeCut} => (cut.hcut_eq e.val).mp e.property)
  let removed : Finset V := cut.edgeCut.attach.image inner
  have smallRemoved : removed.card ≤ 2 :=
    (Finset.card_image_le.trans (by simpa using small))
  have chosen_removed (e : {e : G.edgeSet // e ∈ cut.edgeCut}) : inner e ∈ removed :=
    Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩
  have removed_inside : ∀ v ∈ removed, cut.side v := by
    intro v member
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp member
    exact innerSide e
  obtain ⟨root, rootSide, p, cycle, support⟩ := cut.hinside_cycle
  obtain ⟨u, uSupport, aliveU⟩ := cycle_survives_two p cycle removed smallRemoved
  have sideU := support u uSupport
  obtain ⟨v, sideV, _⟩ := cut.houtside_cycle
  have aliveV : v ∉ removed := fun member => sideV (removed_inside v member)
  have step {x y : V} (adj : G.Adj x y) (alive : x ∉ removed)
      (sideX : cut.side x) : cut.side y := by
    by_contra sideY
    let e : G.edgeSet := ⟨s(x, y), adj⟩
    have inCut : e ∈ cut.edgeCut :=
      (cut.hcut_eq e).mpr ⟨x, y, by simp [e], by simp [e], sideX, sideY⟩
    let marked : {e : G.edgeSet // e ∈ cut.edgeCut} := ⟨e, inCut⟩
    have ends : inner marked = x ∨ inner marked = y := by
      simpa only [e, marked, Sym2.mem_iff] using innerEdge marked
    rcases ends with same | same
    · exact alive (same ▸ chosen_removed marked)
    · exact sideY (same ▸ innerSide marked)
  obtain ⟨path⟩ := (connected removed smallRemoved).preconnected ⟨u, aliveU⟩ ⟨v, aliveV⟩
  have carries {x y : {v : V // v ∉ removed}}
      (walk : (G.induce {v | v ∉ removed}).Walk x y) : cut.side x.val → cut.side y.val := by
    induction walk with
    | nil => exact id
    | @cons x y z adj walk ih => exact fun sideX => ih (step adj x.property sideX)
  exact sideV (carries path sideU)

end
end Mettapedia.GraphTheory.FourColor.ThreeVertexCyclicCuts
