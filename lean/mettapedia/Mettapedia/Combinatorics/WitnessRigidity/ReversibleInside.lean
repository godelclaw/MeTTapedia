import Mettapedia.Combinatorics.WitnessRigidity.ReversibleSubset

/-!
# Hitting all translates inside one set

If a set of answers meets every translate of a subset under
permutations preserving the ambient set, their sizes must sum
to more than the size of that ambient set.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset

variable {I : Type*} [DecidableEq I] {s t u : Finset I}

theorem inside (sub : t ⊆ s) (sub' : u ⊆ s) (eq : t.card = u.card) :
    ∃ g : Perm I, g • s = s ∧ g • t = u := by
  let e := t.equivOfCardEq eq
  let f (i : t) : s := ⟨i.val,sub i.property⟩
  let k (i : t) : s := ⟨(e i).val,sub' (e i).property⟩
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair f k
    (fun a b h => Subtype.ext (congrArg (fun z : s => z.val) h))
    (fun a b h => e.injective (Subtype.ext (congrArg (fun z : s => z.val) h)))
  let g : Perm I := p.extendSubtype
  refine ⟨g,eq_of_subset_of_card_le ?_ (size g s).ge,eq_of_subset_of_card_le ?_ (by rw [size,eq])⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_smul_finset.mp hj
    exact p.extendSubtype_mem i hi
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_smul_finset.mp hj
  change p.extendSubtype i ∈ u
  rw [p.extendSubtype_apply_of_mem i (sub hi)]
  change (p (f ⟨i,hi⟩)).val ∈ u
  rw [hp]
  exact (e ⟨i,hi⟩).property

theorem hit_lower (sub : t ⊆ s) (meet : ∀ g : Perm I, g • s = s →
    ∃ i ∈ g • t, i ∈ u) : s.card < t.card + u.card := by
  by_contra! h
  have enough : t.card ≤ (s \ u).card := by
    have := card_le_card_sdiff_add_card (s := s) (t := u)
    omega
  obtain ⟨v,hv,eq⟩ := exists_subset_card_eq enough
  obtain ⟨g,gs,gt⟩ := inside sub (hv.trans sdiff_subset) eq.symm
  obtain ⟨i,hi,mem⟩ := meet g gs
  rw [gt] at hi
  exact (mem_sdiff.mp (hv hi)).2 mem

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
