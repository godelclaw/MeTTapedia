import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradePieces

/-!
# Separating all directed conflicts by a bounded partition of each color
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


structure Tests (S : Finset I) (f : I → K) (u : ℕ) (A : Finset (Finset I)) : Prop where
  small : ∀ T ∈ A, T.card ≤ u
  hit : ∀ i ∈ S, ∃ T ∈ A, i ∈ T ∧ ∀ j ∈ T, j ∈ S ∧ f i = f j

theorem labels [Fintype K] (S : Finset I) (f : I → K) (hu : 0 < u) :
    ∃ A, Tests S f u A ∧ A.card*u ≤ S.card+Fintype.card K*(u-1) := by
  let F := fun c => S.filter fun i => f i = c
  choose B hB using fun c => slice hu (F c)
  refine ⟨univ.biUnion B,⟨?_,?_⟩,?_⟩
  · intro T ht
    obtain ⟨c,_,hb⟩ := mem_biUnion.mp ht
    exact (hB c).small T hb
  · intro i hi
    obtain ⟨T,ht,hh⟩ := (hB (f i)).covers i (mem_filter.mpr ⟨hi,rfl⟩)
    refine ⟨T,mem_biUnion.mpr ⟨_,mem_univ _,ht⟩,hh,fun j hj => ?_⟩
    obtain ⟨hs,he⟩ := mem_filter.mp ((hB (f i)).inside T ht hj)
    exact ⟨hs,he.symm⟩
  have he : S.card = ∑ c, (F c).card :=
    card_eq_sum_card_fiberwise (f := f) fun _ _ => mem_univ _
  apply (Nat.mul_le_mul_right u (card_biUnion_le ..)).trans
  rw [sum_mul]
  exact (sum_le_sum fun c _ => (hB c).cost).trans_eq
    (by rw [sum_add_distrib,← he,sum_const,card_univ,smul_eq_mul])

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
