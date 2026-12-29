import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsLocal

/-!
# An exact ratio bound for sampling without replacement
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts
open scoped Classical

noncomputable section


variable {A : Type*} [Fintype A] [DecidableEq A] {a : A} {S T : Finset A}

/-- The transposition records a free slot in T, excluding all the images
that the smaller event has already used. -/
theorem next_free (ha : a ∉ S) (T : Finset A) :
    (insidePerms (insert a S) T).card * Sᶜ.card ≤
      (insidePerms S T).card * (T.card - S.card) := by
  let R (σ : Equiv.Perm A) := {σ} ×ˢ (T \ S.image σ)
  rw [← card_product]
  have hc : ((insidePerms S T).biUnion R).card ≤ (insidePerms S T).card * (T.card-S.card) := by
    refine le_trans card_biUnion_le ?_
    have he (σ) (hσ : σ ∈ insidePerms S T) : (R σ).card = T.card-S.card := by
      have hh : S.image σ ⊆ T := by
        intro b hb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        exact (mem_filter.mp hσ).2 _ hi
      simp only [R,card_product,card_singleton,one_mul,card_sdiff_of_subset hh,
        card_image_of_injective S σ.injective]
    exact (sum_congr rfl he).le.trans_eq (by simp)
  apply le_trans _ hc
  apply card_le_card_of_injOn (exchange a) _ (exchange_injective a).injOn
  rintro ⟨σ,b⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  have hg := (mem_filter.mp hp).2
  have hb : b ∉ S := mem_compl.mp hq
  have hx (i) (hi : i ∈ S) : (σ * Equiv.swap a b) i = σ i := by
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne]
    · exact fun he => ha (he ▸ hi)
    exact fun he => hb (he ▸ hi)
  refine mem_biUnion.mpr ⟨σ * Equiv.swap a b,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_product.mpr ⟨mem_singleton_self _,mem_sdiff.mpr ⟨hg _ (mem_insert_self _ _),?_⟩⟩⟩
  · intro i hi
    rw [hx i hi]
    exact hg _ (mem_insert_of_mem hi)
  intro h'
  obtain ⟨i,hi,he⟩ := mem_image.mp h'
  change (σ * Equiv.swap a b) i = σ a at he
  rw [hx i hi] at he
  exact ha (σ.injective he ▸ hi)

theorem sample (S T : Finset A) :
    (insidePerms S T).card * (Fintype.card A)^S.card ≤
      Fintype.card (Equiv.Perm A) * T.card^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [insidePerms]
  | @insert a S ha ih =>
    have hn : 0 < Sᶜ.card := card_pos.mpr ⟨a,mem_compl.mpr ha⟩
    have hr : (T.card-S.card) * Fintype.card A ≤ T.card * Sᶜ.card := by
      by_cases h : T.card ≤ S.card
      · simp [Nat.sub_eq_zero_of_le h]
      rw [card_compl, Nat.sub_mul, Nat.mul_sub]
      rw [mul_comm T.card S.card]
      have := Nat.mul_le_mul_left S.card (card_le_univ T)
      omega
    have hs : (insidePerms (insert a S) T).card * Fintype.card A ≤
        (insidePerms S T).card * T.card := by
      apply Nat.le_of_mul_le_mul_right _ hn
      rw [mul_right_comm, mul_assoc (insidePerms S T).card]
      exact (Nat.mul_le_mul_right _ (next_free ha T)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hr)
    rw [card_insert_of_notMem ha,pow_succ,pow_succ,← mul_assoc,← mul_assoc,
      mul_right_comm (insidePerms (insert a S) T).card]
    exact (Nat.mul_le_mul_right _ hs).trans
      (by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ ih)

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
