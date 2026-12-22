import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import FourColor.Color

/-!
# Exact joint phase compatibility on a bichromatic graph

An independent switch choice at each vertex preserves proper colouring
exactly when the choices agree along every bichromatic edge. Consequently
they agree throughout each actual bichromatic component. The condition is
necessary as well as sufficient, including when the component has cycles.
-/

namespace FourColor.JointVertexPhase

open SimpleGraph

def active (a b c : Color) : Prop := c = a ∨ c = b
instance (a b c : Color) : Decidable (active a b c) := by unfold active; infer_instance
def switched (a b : Color) (phase : Bool) (c : Color) : Color :=
  if phase then Equiv.swap a b c else c

private theorem edge_criterion : ∀ a b x y : Color, x ≠ y →
    ∀ p q : Bool, (switched a b p x ≠ switched a b q y ↔
      (active a b x → active a b y → p = q)) := by decide +kernel

variable {V : Type*} (G : SimpleGraph V) (C : G.Coloring Color)
  (a b : Color) (phase : V → Bool)

theorem proper_iff :
    (∀ u v, G.Adj u v → switched a b (phase u) (C u) ≠ switched a b (phase v) (C v)) ↔
      ∀ u v, G.Adj u v → active a b (C u) → active a b (C v) → phase u = phase v := by
  constructor
  · intro proper u v edge
    exact (edge_criterion a b _ _ (C.valid edge) _ _).mp (proper u v edge)
  · intro coherent u v edge
    exact (edge_criterion a b _ _ (C.valid edge) _ _).mpr (coherent u v edge)

def activeGraph : SimpleGraph {v : V // active a b (C v)} := G.induce {v | active a b (C v)}

theorem phase_along_walk
    (proper : ∀ u v, G.Adj u v → switched a b (phase u) (C u) ≠ switched a b (phase v) (C v))
    {u v : {v : V // active a b (C v)}} (walk : (activeGraph G C a b).Walk u v) :
    phase u.val = phase v.val := by
  have coherent := (proper_iff G C a b phase).mp proper
  induction walk with
  | nil => rfl
  | @cons u w v edge walk ih =>
    exact (coherent u.val w.val edge u.property w.property).trans ih

theorem phase_on_component
    (proper : ∀ u v, G.Adj u v → switched a b (phase u) (C u) ≠ switched a b (phase v) (C v))
    {u v : {v : V // active a b (C v)}} (joined : (activeGraph G C a b).Reachable u v) :
    phase u.val = phase v.val := by
  obtain ⟨walk⟩ := joined
  exact phase_along_walk G C a b phase proper walk

/-- Cutting an actual component into separately switched pieces cannot
hide a mismatched phase across their common edge. -/
theorem incompatible_edge (u v : V) (edge : G.Adj u v)
    (hu : active a b (C u)) (hv : active a b (C v)) (mismatch : phase u ≠ phase v) :
    switched a b (phase u) (C u) = switched a b (phase v) (C v) := by
  by_contra proper
  exact mismatch ((edge_criterion a b _ _ (C.valid edge) _ _).mp proper hu hv)

noncomputable section

/-- One actual component, supplied by reachability from its active root. -/
def componentPhase (root : {v : V // active a b (C v)}) (v : V) : Bool := by
  classical
  exact if h : active a b (C v)
    then decide ((activeGraph G C a b).Reachable root ⟨v,h⟩) else false

theorem component_coherent (root : {v : V // active a b (C v)}) (u v : V)
    (edge : G.Adj u v) (hu : active a b (C u)) (hv : active a b (C v)) :
    componentPhase G C a b root u = componentPhase G C a b root v := by
  classical
  have step : (activeGraph G C a b).Adj ⟨u,hu⟩ ⟨v,hv⟩ := edge
  have reachable : (activeGraph G C a b).Reachable root ⟨u,hu⟩ ↔
      (activeGraph G C a b).Reachable root ⟨v,hv⟩ :=
    ⟨fun h => h.trans step.reachable,fun h => h.trans step.symm.reachable⟩
  simp only [componentPhase,dite_eq_left hu,dite_eq_left hv]
  exact congrArg (fun q : Prop => decide q) (propext reachable)

def componentSwitch (root : {v : V // active a b (C v)}) : G.Coloring Color :=
  .mk (fun v => switched a b (componentPhase G C a b root v) (C v)) (by
    intro u v edge
    exact (proper_iff G C a b (componentPhase G C a b root)).mpr
      (component_coherent G C a b root) u v edge)

end
end FourColor.JointVertexPhase
