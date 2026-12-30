import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeMoment

/-!
# Pooling the residual sets across weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


structure Partial (V : Finset (Finset I)) (S : Finset I) (u : ℕ)
    (A : Finset (Finset I)) : Prop where
  small : ∀ R ∈ A, R.card ≤ u
  repairs : ∀ i ∈ S, ∀ j, Deficit V i j → ∃ R ∈ A, i ∈ R ∧ j ∉ R

variable [Fintype I]

theorem pool {f : I → ℕ} (hm : ∀ i, f i < m) (hu : 0 < u)
    (hd : ∀ i j, Deficit V i j → f i ≠ f j) :
    ∃ A S, Partial V (univ \ S) u A ∧ A.card*u+2*S.card ≤ Fintype.card I+loss f u m := by
  choose B T h using fun j => choose_tests hu (level f j)
  let A := (range m).biUnion B
  let S := (range m).biUnion T
  refine ⟨A,S,⟨?_,?_⟩,?_⟩
  · intro R hr
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hr
    exact (h j).small _ hj
  · intro i hi j hij
    have hg := mem_range.mpr (hm i)
    have ht : i ∉ T (f i) := fun h => (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨_,hg,h⟩)
    obtain ⟨R,hr,hi⟩ := (h (f i)).covers _ (mem_filter.mpr ⟨mem_univ _,rfl⟩) ht
    exact ⟨R,mem_biUnion.mpr ⟨_,hg,hr⟩,hi,fun hh =>
      hd i j hij (mem_filter.mp ((h (f i)).inside R hr hh)).2.symm⟩
  have he := level_sum hm (fun _ => 1)
  simp only [one_mul,sum_const,card_univ,smul_eq_mul,mul_one] at he
  apply (Nat.add_le_add (Nat.mul_le_mul_right u (card_biUnion_le ..))
    (Nat.mul_le_mul_left 2 (card_biUnion_le ..))).trans
  rw [sum_mul,mul_sum,← sum_add_distrib,← he,loss,← sum_add_distrib]
  exact sum_le_sum fun j _ => (h j).cost

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
