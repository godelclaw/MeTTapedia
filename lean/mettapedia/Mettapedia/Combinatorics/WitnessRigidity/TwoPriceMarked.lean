import Mettapedia.Combinatorics.WitnessRigidity.TwoPricePlain

/-!
# Adding marked roots preserves the comparison at their full vertex cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

def Bound (E : V → V → Prop) (A s : Finset V) :=
  ∃ m : Witness E A s, Estimate (s \ A).card (s ∩ A).card m.size

theorem Plain.bound (p : Plain E s) (avoid : ∀ i ∈ s, i ∉ A) : Bound E A s := by
  obtain ⟨m,hm⟩ : ∃ m : Witness E ∅ s, Good s.card m.size := by
    rcases p with ⟨m,h⟩ | ⟨m,h⟩
    · exact ⟨tied m,h⟩
    exact ⟨m,absorb h⟩
  let n : Witness E A s := { m with valid := fun i j h => (notMem_empty j (m.valid i j h)).elim }
  refine ⟨n,?_⟩
  have apart := disjoint_left.mpr avoid
  rw [sdiff_eq_self_of_disjoint apart,disjoint_iff_inter_eq_empty.mp apart,card_empty]
  exact hm

theorem Bound.add (p : Bound E A s) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (fresh : v ∉ s) (step : Step E A s v) : Bound E A (insert v s) := by
  obtain ⟨m,h⟩ := p
  obtain ⟨n,eq⟩ := m.grow sym irr fresh step
  refine ⟨n,?_⟩
  rw [eq,choices]
  by_cases mark : v ∈ A
  · have away : v ∉ s ∩ A := fun m => fresh (mem_inter.mp m).1
    rw [insert_inter_of_mem mark,insert_sdiff_of_mem _ mark,
      card_insert_of_notMem away,ite_eq_left mark]
    exact h.grow (v := 0) (l := 1) (w := 3) (by unfold Estimate; decide)
  have away : v ∉ s \ A := fun m => fresh (mem_sdiff.mp m).1
  rw [insert_inter_of_notMem mark,insert_sdiff_of_notMem _ mark,
    card_insert_of_notMem away,ite_eq_right mark]
  exact h.grow (v := 1) (l := 0) (w := 2) (by unfold Estimate; decide)

theorem bound (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (safe : Safe E A)
    (sparse : Sparse E) (bip : Bipartite E) (s : Finset V) : Bound E A s :=
  safe.induct _ (fun t avoid => (plain sym irr sparse bip t).bound avoid)
    (fun _ _ f l p => p.add sym irr f l) s

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
