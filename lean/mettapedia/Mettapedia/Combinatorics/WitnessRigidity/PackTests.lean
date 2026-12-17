import Mettapedia.Combinatorics.WitnessRigidity.BlockReadings

/-!
# Combining tests in positive characteristic

On any region where the tests take values zero or one, the
sum of fewer than p tests vanishes exactly when all do.
An earlier batch of equations can enforce this region.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X J I K : Type*} [Field K] [Fintype J] [Fintype I]
  {V : Set (X → K)} {D : X → Prop} {d p : ℕ}

omit [Fintype J] in
theorem sum_zeros [CharP K p] (S : Finset J) (small : S.card < p)
    (u : J → K) (binary : ∀ j ∈ S, u j = 0 ∨ u j = 1) :
    (∑ j ∈ S, u j) = 0 ↔ ∀ j ∈ S, u j = 0 := by
  classical
  refine ⟨?_,sum_eq_zero⟩
  have he : ∑ j ∈ S, u j = ∑ j ∈ S, if u j ≠ 0 then (1:K) else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rcases binary j hj with h|h <;> simp [h]
  rw [he,sum_boole,CharP.cast_eq_zero_iff K p]
  intro dv j hj
  by_contra hn
  have h := card_pos.mpr (show (S.filter (fun j => u j ≠ 0)).Nonempty from
    ⟨j,mem_filter.mpr ⟨hj,hn⟩⟩)
  exact (not_lt.mpr (Nat.le_of_dvd h dv)) ((card_filter_le _ _).trans_lt small)

theorem pack_boolean (p : ℕ) [CharP K p] (pos : 0 < p)
    (capacity : Fintype.card J ≤ Fintype.card I * (p-1))
    (f : J → X → K) (cost : ∀ j, f j ∈ power V d)
    (binary : ∀ x, D x → ∀ j, f j x = 0 ∨ f j x = 1) :
    ∃ g : I → X → K, (∀ i, g i ∈ power V d) ∧
      ∀ x, D x → ((∀ i, g i x = 0) ↔ ∀ j, f j x = 0) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (I × Fin (p-1)) by simpa)
  let S := fun i => univ.filter (fun j => (e j).1 = i)
  have size (i) : (S i).card < p := by
    have le : (S i).card ≤ (univ : Finset (Fin (p-1))).card := by
      apply card_le_card_of_injOn (fun j => (e j).2) (fun _ _ => mem_univ _)
      intro a ha b hb he
      exact e.injective (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)
    simp only [card_univ,Fintype.card_fin] at le
    omega
  refine ⟨fun i x => ∑ j ∈ S i, f j x,fun i => sum _ f (fun j _ => cost j),?_⟩
  intro x hx
  simp only [sum_zeros _ (size _) (fun j => f j x) (fun j _ => binary x hx j)]
  exact ⟨fun h j => h (e j).1 j (mem_filter.mpr ⟨mem_univ _,rfl⟩),fun h _ j _ => h j⟩

theorem join_tests {A B : Type*} [Fintype A] [Fintype B]
    (capacity : Fintype.card A + Fintype.card B ≤ Fintype.card I)
    (f : A → X → K) (g : B → X → K)
    (cf : ∀ a, f a ∈ power V d) (cg : ∀ b, g b ∈ power V d) :
    ∃ t : I → X → K, (∀ i, t i ∈ power V d) ∧
      ∀ x, (∀ i, t i x = 0) ↔ (∀ a, f a x = 0) ∧ ∀ b, g b x = 0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (A ⊕ B) ≤ Fintype.card I by simpa)
  let t (i : I) := if h : ∃ c, e c = i then Sum.elim f g h.choose else 0
  have at_e (c) : t (e c) = Sum.elim f g c := by
    have h : ∃ k, e k = e c := ⟨c,rfl⟩
    unfold t
    rw [dite_eq_left h,e.injective h.choose_spec]
  refine ⟨t,?_,?_⟩
  · intro i
    by_cases h : ∃ c, e c = i
    · obtain ⟨c,rfl⟩ := h
      rw [at_e]
      cases c with
      | inl a => exact cf a
      | inr b => exact cg b
    simp only [t,dite_eq_right h]
    exact Submodule.zero_mem _
  intro x
  constructor
  · intro h
    exact ⟨fun a => by simpa [at_e] using h (e (.inl a)),fun b => by
      simpa [at_e] using h (e (.inr b))⟩
  rintro ⟨a,b⟩ i
  by_cases h : ∃ c, e c = i
  · obtain ⟨c,rfl⟩ := h
    rw [at_e]
    cases c <;> simp [a,b]
  simp only [t,dite_eq_right h,Pi.zero_apply]

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
