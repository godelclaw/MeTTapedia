import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Chain

/-!
# Deleting independent vertices with connected neighbour paths

Each deleted vertex is bypassed inside its retained neighbourhood. The
same projection transports every ambient walk, so the retained graph is
connected. This is a geometric path argument without colouring input.
-/

namespace FourColor.IndependentVertexDeletion

open SimpleGraph
variable {V : Type*} (G : SimpleGraph V) (kept : Set V)

theorem list_reaches (vertices : List V) (chain : vertices.IsChain G.Adj)
    (inside : ∀ v ∈ vertices, v ∈ kept) (u v : V) (hu : u ∈ vertices) (hv : v ∈ vertices) :
    (G.induce kept).Reachable ⟨u,inside u hu⟩ ⟨v,inside v hv⟩ := by
  induction vertices generalizing u v with
  | nil => simp only [List.not_mem_nil] at hu
  | cons a tail ih =>
    cases tail with
    | nil =>
      have first : u = a := by simpa only [List.mem_singleton] using hu
      have second : v = a := by simpa only [List.mem_singleton] using hv
      subst u; subst v
      exact .refl _
    | cons b tail =>
      have next := List.isChain_cons_cons.mp chain
      have rest : ∀ x ∈ b::tail, x ∈ kept := fun x hx => inside x (List.mem_cons_of_mem a hx)
      have among := ih next.2 rest
      have step : (G.induce kept).Adj ⟨a,inside a (by simp)⟩ ⟨b,rest b (by simp)⟩ := next.1
      rcases List.mem_cons.mp hu with rfl | hu_tail
      · rcases List.mem_cons.mp hv with rfl | hv_tail
        · exact .refl _
        · exact step.reachable.trans (among b v (by simp) hv_tail)
      · rcases List.mem_cons.mp hv with rfl | hv_tail
        · exact ((among b u (by simp) hu_tail).symm).trans step.symm.reachable
        · exact among u v hu_tail hv_tail

noncomputable section

variable (root : ∀ v, v ∉ kept → {w : V // w ∈ kept ∧ G.Adj v w})

def project (v : V) : kept := by
  classical
  exact if h : v ∈ kept then ⟨v,h⟩ else ⟨(root v h).val,(root v h).property.1⟩

theorem project_kept (v : kept) : project G kept root v.val = v := by
  classical
  simp only [project,dite_eq_left v.property]

variable (independent : ∀ u, u ∉ kept → ∀ v, v ∉ kept → ¬G.Adj u v)
  (neighbours : ∀ x, x ∉ kept → ∀ u v : kept,
    G.Adj x u.val → G.Adj x v.val → (G.induce kept).Reachable u v)

include independent neighbours in
theorem project_edge {u v : V} (edge : G.Adj u v) :
    (G.induce kept).Reachable (project G kept root u) (project G kept root v) := by
  classical
  by_cases hu : u ∈ kept
  · by_cases hv : v ∈ kept
    · simpa only [project,dite_eq_left hu,dite_eq_left hv] using
        (show (G.induce kept).Adj ⟨u,hu⟩ ⟨v,hv⟩ from edge).reachable
    · simp only [project,dite_eq_left hu,dite_eq_right hv]
      exact neighbours v hv ⟨u,hu⟩ _ edge.symm (root v hv).property.2
  · by_cases hv : v ∈ kept
    · simp only [project,dite_eq_right hu,dite_eq_left hv]
      exact neighbours u hu _ ⟨v,hv⟩ (root u hu).property.2 edge
    · exact (independent u hu v hv edge).elim

include root independent neighbours in
theorem connected (ambient : G.Connected) (inhabited : Nonempty kept) : (G.induce kept).Connected := by
  have follows {u v : V} (walk : G.Walk u v) :
      (G.induce kept).Reachable (project G kept root u) (project G kept root v) := by
    induction walk with
    | nil => exact .refl _
    | cons edge walk ih => exact (project_edge G kept root independent neighbours edge).trans ih
  let := inhabited
  refine ⟨fun u v => ?_⟩
  obtain ⟨walk⟩ := ambient.preconnected u.val v.val
  simpa only [project_kept] using follows walk

end
end FourColor.IndependentVertexDeletion
