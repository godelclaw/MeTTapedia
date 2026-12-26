import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutNetwork

/-!
# Capacity of a network cut

The product of the state counts on crossing links is an upper bound.
Equality requires realizing every tuple on the crossing links. The
global realizability property below asks for every link simultaneously.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

namespace Network

variable {I H E V K : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype E] {G : Network I H E V} {W : H → Finset V}

def Within (G : Network I H E V) (W : H → Finset V) :=
  ∀ p, G.valid p → ∀ h, G.send h (p (G.src h)) ∈ W h

def Full (G : Network I H E V) (W : H → Finset V) :=
  ∀ g : H → V, (∀ h, g h ∈ W h) → ∃ p, G.valid p ∧ ∀ h, G.send h (p (G.src h)) = g h

noncomputable def boundary (G : Network I H E V) (s : Finset I) : Finset H :=
  univ.filter (G.crosses s)

noncomputable def capacity (G : Network I H E V) (W : H → Finset V) (s : Finset I) :=
  ∏ h ∈ G.boundary s, (W h).card

noncomputable def options (G : Network I H E V) (W : H → Finset V) (s : Finset I) (h : H) :=
  if G.crosses s h then (W h).image some else {none}

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem options_card (G : Network I H E V) (W : H → Finset V) (s : Finset I) :
    (Fintype.piFinset (G.options W s)).card = G.capacity W s := by
  rw [Fintype.card_piFinset, capacity, boundary, prod_filter]
  refine prod_congr rfl fun h _ => ?_
  by_cases e : G.crosses s h
  · simp [options,e,card_image_of_injective _ (Option.some_injective V)]
  · simp [options,e]

theorem Within.subset (bound : G.Within W) (s : Finset I) :
    traces G.valid (G.trace s) ⊆ Fintype.piFinset (G.options W s) := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_traces.mp ht
  apply Fintype.mem_piFinset.mpr
  intro h
  by_cases e : G.crosses s h <;> simp [trace,options,e,bound p hp h]

omit [DecidableEq H] in
theorem Within.le (bound : G.Within W) (s : Finset I) :
    G.count s ≤ G.capacity W s := by
  classical
  rw [count, ← options_card]
  exact card_le_card (bound.subset s)

omit [Fintype I] [DecidableEq I] [Fintype E] [Fintype H] [DecidableEq H] in
theorem option_completion (s : Finset I) (h : H) (a : Option V) (ok : a ∈ G.options W s h)
    (nonempty : (W h).Nonempty) :
    ∃ v ∈ W h, (if G.crosses s h then some v else none) = a := by
  by_cases e : G.crosses s h
  · simpa only [options,e,↓reduceIte,mem_image] using ok
  · obtain ⟨v,hv⟩ := nonempty
    simp [options,e] at ok
    exact ⟨v,hv,by simp [e,ok]⟩

omit [DecidableEq H] in
theorem Full.count_eq (full : G.Full W) (bound : G.Within W)
    (pos : ∀ h, (W h).Nonempty) (s : Finset I) : G.count s = G.capacity W s := by
  classical
  rw [count, ← options_card]
  apply congrArg Finset.card
  apply Subset.antisymm (bound.subset s)
  intro t ht
  choose v hv eq using fun h => option_completion s h (t h) (Fintype.mem_piFinset.mp ht h) (pos h)
  obtain ⟨p,ok,hp⟩ := full v hv
  refine mem_traces.mpr ⟨p,ok,?_⟩
  funext h
  rw [trace, hp]
  exact eq h

end Network

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
