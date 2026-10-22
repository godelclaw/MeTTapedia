import FourColor.Color
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Gluing an induced core to one complete exterior field

Every exterior observation below is read from the same field. Internal
properness, boundary avoidance and proper retained edges reconstruct one
whole colouring. The exterior need not be proper on vertices which are
about to be recoloured; no independent marginal witnesses are used.
-/

namespace FourColor.InducedCoreReconstruction

open SimpleGraph

noncomputable section

theorem reconstruct {I V : Type*} {H : SimpleGraph I} {G : SimpleGraph V}
    (e : H ↪g G) (exterior : V → Color) (core : H.Coloring Color)
    (ports : ∀ i v, G.Adj (e i) v → v ∉ Set.range e → core i ≠ exterior v)
    (retained : ∀ u v, u ∉ Set.range e → v ∉ Set.range e →
      G.Adj u v → exterior u ≠ exterior v) :
    ∃ full : G.Coloring Color, ∀ v, v ∉ Set.range e → full v = exterior v := by
  classical
  let value : V → Color := fun v => if h : ∃ i, e i = v then core h.choose else exterior v
  have inside (i : I) : value (e i) = core i := by
    have h : ∃ j, e j = e i := ⟨i,rfl⟩
    simp only [value,dite_eq_left h]
    exact congrArg core (e.injective h.choose_spec)
  have outside (v : V) (h : v ∉ Set.range e) : value v = exterior v := dite_eq_right h
  have valid {u v : V} (edge : G.Adj u v) : value u ≠ value v := by
    by_cases hu : u ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hu
      rw [inside]
      by_cases hv : v ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hv
        rw [inside]
        exact core.valid (e.map_rel_iff.mp edge)
      · rw [outside v hv]
        exact ports i v edge hv
    · rw [outside u hu]
      by_cases hv : v ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hv
        rw [inside]
        exact (ports j u edge.symm hu).symm
      · rw [outside v hv]
        exact retained u v hu hv edge
  exact ⟨.mk value (fun edge => valid edge),outside⟩

end
end FourColor.InducedCoreReconstruction
