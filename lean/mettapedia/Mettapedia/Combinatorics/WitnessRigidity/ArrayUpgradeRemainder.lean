import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeObstruction

/-!
# One test for a half-full bucket or two incidences per residual column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


structure Choice (S : Finset I) (u : ℕ) (A : Finset (Finset I)) (T : Finset I) : Prop where
  inside : ∀ R ∈ A, R ⊆ S
  small : ∀ R ∈ A, R.card ≤ u
  covers : ∀ i ∈ S, i ∉ T → ∃ R ∈ A, i ∈ R
  rest : T ⊆ S
  cost : A.card*u+2*T.card ≤ S.card+min (u/2) S.card

theorem choose_tests (hu : 0 < u) (S : Finset I) : ∃ A T, Choice S u A T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ u
    · by_cases ht : 2*S.card ≤ u
      · refine ⟨∅,S,by simp,by simp,fun _ hi hh => (hh hi).elim,Subset.rfl,?_⟩
        rw [card_empty,zero_mul]
        omega
      refine ⟨{S},∅,by simp,by simpa,fun i hi _ => ⟨S,mem_singleton_self _,hi⟩,
        empty_subset _,?_⟩
      rw [card_singleton,one_mul,card_empty]
      omega
    obtain ⟨R,hr,hc⟩ := exists_subset_card_eq (le_of_not_ge hs)
    have hh := card_sdiff_of_subset hr
    have hv : S \ R ⊂ S :=
      ⟨sdiff_subset,fun h => by have := card_le_card h; omega⟩
    obtain ⟨A,T,ha⟩ := ih _ hv
    refine ⟨insert R A,T,?_,?_,?_,ha.rest.trans sdiff_subset,?_⟩
    · intro B hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hr
      exact (ha.inside B hb).trans sdiff_subset
    · intro B hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hc.le
      exact ha.small _ hb
    · intro i hi ht
      by_cases hj : i ∈ R
      · exact ⟨_,mem_insert_self ..,hj⟩
      obtain ⟨B,hb,hj'⟩ := ha.covers i (mem_sdiff.mpr ⟨hi,hj⟩) ht
      exact ⟨_,mem_insert_of_mem hb,hj'⟩
    have hh' := Nat.mul_le_mul_right u (card_insert_le R A)
    rw [add_mul,one_mul] at hh'
    have := ha.cost
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
