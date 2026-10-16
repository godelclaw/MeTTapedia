import Mettapedia.GraphTheory.FourColor.BoundarySmallCutViability
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Counting the same components on edges and vertices

An edge-incidence graph and its underlying multigraph have the same
components when every vertex is incident to an edge. The equivalence
retains all components and allows parallel edges. This is the counting
bridge between a colouring's Kempe graph and its selected primal edges.
-/

namespace Mettapedia.GraphTheory.FourColor.IncidenceComponentCount

open SimpleGraph GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph BoundarySmallCutViability

noncomputable section

variable {V E : Type*} (H : Multigraph V E) (G : SimpleGraph E)

def Incident (e : E) (v : V) : Prop := H.fst e = v ∨ H.snd e = v

variable
  (adjacency : ∀ e f, G.Adj e f ↔ e ≠ f ∧ ∃ v, Incident H e v ∧ Incident H f v)
  (inhabited : ∀ v, ∃ e, Incident H e v)

private theorem incident_reach (e : E) {v : V} (hv : Incident H e v) :
    H.Reach (H.fst e) v := by
  rcases hv with h | h
  · rw [← h]
    exact .refl
  · rw [← h]
    exact .single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩

include adjacency in
private theorem edges_at_vertex {e f : E} {v : V}
    (he : Incident H e v) (hf : Incident H f v) : G.Reachable e f := by
  classical
  by_cases same : e = f
  · subst f
    exact .refl _
  · exact ((adjacency e f).mpr ⟨same,v,he,hf⟩).reachable

/-- The component equivalence does not discard closed circuits. -/
def componentEquiv : G.ConnectedComponent ≃ Quotient (componentSetoid H) := by
  classical
  let representative (v : V) : E := (inhabited v).choose
  have based (v : V) : Incident H (representative v) v := (inhabited v).choose_spec
  have edge_representative (e : E) (v : V) (hv : Incident H e v) :
      G.connectedComponentMk e = G.connectedComponentMk (representative v) :=
    ConnectedComponent.sound (edges_at_vertex H G adjacency hv (based v))
  have alongStep {u v : V} (step : H.Step u v) :
      G.connectedComponentMk (representative u) =
        G.connectedComponentMk (representative v) := by
    obtain ⟨e,_,ends⟩ := step
    rcases ends with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · exact (edge_representative e u (.inl hu)).symm.trans
        (edge_representative e v (.inr hv))
    · exact (edge_representative e u (.inr hu)).symm.trans
        (edge_representative e v (.inl hv))
  have alongReach {u v : V} (path : H.Reach u v) :
      G.connectedComponentMk (representative u) =
        G.connectedComponentMk (representative v) := by
    induction path with
    | refl => rfl
    | tail _ step ih => exact ih.trans (alongStep step)
  have edgeReach {e f : E} (path : G.Reachable e f) :
      H.Reach (H.fst e) (H.fst f) := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact .refl
    | @tail f g _ step ih =>
      obtain ⟨_,v,hf,hg⟩ := (adjacency f g).mp step
      exact ih.trans ((incident_reach H f hf).trans (reach_symm (incident_reach H g hg)))
  let forward : G.ConnectedComponent → Quotient (componentSetoid H) :=
    Quot.lift (fun e => Quotient.mk _ (H.fst e)) (fun _ _ path => Quotient.sound (edgeReach path))
  let backward : Quotient (componentSetoid H) → G.ConnectedComponent :=
    Quotient.lift (fun v => G.connectedComponentMk (representative v))
      (fun _ _ path => alongReach path)
  refine ⟨forward,backward,?_,?_⟩
  · intro component
    induction component using ConnectedComponent.ind with
    | h e => exact (edge_representative e (H.fst e) (.inl rfl)).symm
  · intro component
    induction component using Quotient.inductionOn with
    | h v => exact Quotient.sound (incident_reach H (representative v) (based v))

include adjacency inhabited in
theorem component_count :
    Nat.card G.ConnectedComponent = Nat.card (Quotient (componentSetoid H)) :=
  Nat.card_congr (componentEquiv H G adjacency inhabited)

end
end Mettapedia.GraphTheory.FourColor.IncidenceComponentCount
