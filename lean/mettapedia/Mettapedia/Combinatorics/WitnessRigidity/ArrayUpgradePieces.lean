import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleThreshold

/-!
# Refining a label class into rows of bounded size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


structure Slices (S : Finset I) (u : ℕ) (A : Finset (Finset I)) : Prop where
  inside : ∀ T ∈ A, T ⊆ S
  small : ∀ T ∈ A, T.card ≤ u
  covers : ∀ i ∈ S, ∃ T ∈ A, i ∈ T
  cost : A.card*u ≤ S.card+(u-1)

theorem slice (hu : 0 < u) (S : Finset I) : ∃ A, Slices S u A := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨∅,by constructor <;> simp⟩
    by_cases hs : S.card ≤ u
    · have hp := card_pos.mpr h
      refine ⟨{S},?_,?_,?_,?_⟩
      · simp
      · simpa
      · exact fun i hi => ⟨S,mem_singleton_self _,hi⟩
      rw [card_singleton,one_mul]
      omega
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (le_of_not_ge hs)
    have hh := card_sdiff_of_subset ht
    have hv : S \ T ⊂ S :=
      ⟨sdiff_subset,fun h => by have := card_le_card h; omega⟩
    obtain ⟨A,ha⟩ := ih _ hv
    refine ⟨insert T A,?_,?_,?_,?_⟩
    · intro B hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ht
      exact (ha.inside B hb).trans sdiff_subset
    · intro B hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hc.le
      exact ha.small _ hb
    · intro i hi
      by_cases hj : i ∈ T
      · exact ⟨_,mem_insert_self ..,hj⟩
      obtain ⟨B,hb,hj'⟩ := ha.covers i (mem_sdiff.mpr ⟨hi,hj⟩)
      exact ⟨_,mem_insert_of_mem hb,hj'⟩
    apply (Nat.mul_le_mul_right u (card_insert_le _ _)).trans
    rw [add_mul,one_mul]
    have := ha.cost
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
