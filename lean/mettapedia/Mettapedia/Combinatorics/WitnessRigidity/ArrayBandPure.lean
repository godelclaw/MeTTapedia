import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandLocal

/-!
# A label partition paying one incidence per object
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


def work (A : Finset (Finset I)) := ∑ T ∈ A, T.card

theorem work_union (A B : Finset (Finset I)) : work (A ∪ B) ≤ work A+work B := by
  unfold work
  rw [← sum_union_inter]
  exact Nat.le_add_right ..

structure Pure (G : Finset I) (f : I → J) (k : ℕ) (A : Finset (Finset I)) : Prop where
  inside : ∀ T ∈ A, T ⊆ G
  cap : ∀ T ∈ A, T.card ≤ k
  cost : work A ≤ G.card
  hit : ∀ i ∈ G, ∃ T ∈ A, i ∈ T ∧ ∀ j ∈ T, f i = f j

theorem purify {f : I → J} (h : Tests G f k A) :
    ∃ B, Pure G f k B ∧ B.card ≤ A.card := by
  let t (i : I) := if hi : i ∈ G then (h.hit i hi).choose else ∅
  have hh (i) (hi : i ∈ G) : t i ∈ A ∧ i ∈ t i ∧ ∀ j ∈ t i, j ∈ G ∧ f i = f j := by
    simp only [t,dite_eq_left hi]
    exact (h.hit i hi).choose_spec
  let F := fun R : Finset I => G.filter fun i => t i = R
  refine ⟨A.image F,⟨?_,?_,?_,?_⟩,card_image_le⟩
  · intro T ht
    obtain ⟨R,_,rfl⟩ := mem_image.mp ht
    exact filter_subset ..
  · intro T ht
    obtain ⟨R,hr,rfl⟩ := mem_image.mp ht
    apply le_trans _ (h.small _ hr)
    apply card_le_card
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact he ▸ (hh i hi).2.1
  · unfold work
    apply (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
    exact (card_eq_sum_card_fiberwise (f := t) (t := A)
      (fun i hi => (hh i hi).1)).ge
  intro i hi
  refine ⟨_,mem_image_of_mem F (hh i hi).1,mem_filter.mpr ⟨hi,rfl⟩,?_⟩
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact ((hh i hi).2.2 _ (he ▸ (hh j hj).2.1)).2

theorem partitioned [Fintype J] (G : Finset I) (f : I → J) (hk : 0 < k) :
    ∃ B, Pure G f k B ∧ B.card*k ≤ G.card + Fintype.card J*(k-1) := by
  obtain ⟨A,h,hc⟩ := labels G f hk
  obtain ⟨B,hb,hh⟩ := purify h
  exact ⟨B,hb,(Nat.mul_le_mul_right _ hh).trans hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
