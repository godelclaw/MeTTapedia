import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Optimal local read certificates partition the sensitive coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
open Finset
open scoped Classical

variable {I J A B : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable section

variable {P : Finset I} {F : (I → A) → J → B} {f g : I → A}
  {D L : J → Finset I} {i : I} {j : J}

/-- For each table and each required coordinate there is a one-coordinate
change detectable in the output vector. -/
def Detects (P : Finset I) (F : (I → A) → J → B) :=
  ∀ (f : I → A) (i : I), i ∈ P → ∃ g, (∀ a, a ≠ i → f a = g a) ∧ F f ≠ F g

def Local (F : (I → A) → J → B) (f : I → A) (D : J → Finset I) :=
  ∀ j g, (∀ a ∈ D j, f a = g a) → F f j = F g j

structure Tight (P : Finset I) (F : (I → A) → J → B)
    (f : I → A) (D : J → Finset I) : Prop where
  valid : Local F f D
  cost : ∑ j, (D j).card ≤ P.card

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Local.need (h : Local F f D) (hf : Detects P F) (hi : i ∈ P) : ∃ j, i ∈ D j := by
  obtain ⟨g,he,hn⟩ := hf f i hi
  by_contra! hne
  apply hn
  funext j
  exact h j g fun a ha => he a (fun e => hne j (e ▸ ha))

omit [DecidableEq I] [Fintype J] in
theorem Local.assign [Nonempty J] (h : Local F f D) (hf : Detects P F) :
    ∃ c : I → J, ∀ j, P.filter (fun a => c a = j) ⊆ D j := by
  let c (a : I) := if ha : a ∈ P then (h.need hf ha).choose else Classical.arbitrary J
  refine ⟨c,fun j a ha => ?_⟩
  obtain ⟨hp,rfl⟩ := mem_filter.mp ha
  rw [show c a = _ from dite_eq_left hp]
  exact (h.need hf hp).choose_spec

omit [DecidableEq I] in
theorem Tight.partition [Nonempty J] (h : Tight P F f D) (hf : Detects P F) :
    ∃ c : I → J, ∀ j, D j = P.filter (fun a => c a = j) := by
  obtain ⟨c,hc⟩ := h.valid.assign hf
  have ht := sum_le_sum (s := univ) (fun j _ => card_le_card (hc j))
  have hh : ∑ j, (P.filter (fun a => c a = j)).card = P.card := by
    simp [sum_card_fiberwise_eq_card_filter]
  have he := (sum_eq_sum_iff_of_le (s := univ)
    (fun j _ => card_le_card (hc j))).mp (le_antisymm ht (h.cost.trans_eq hh.symm))
  exact ⟨c,fun j => (eq_of_subset_of_card_le (hc j) (he j (mem_univ _)).ge).symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
