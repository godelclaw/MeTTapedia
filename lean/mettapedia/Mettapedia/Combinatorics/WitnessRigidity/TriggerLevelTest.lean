import Mettapedia.Combinatorics.WitnessRigidity.TriggerMandatory

/-!
# Coordinates needed to separate a uniform family of targets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I}


variable {k : ℕ}

theorem separated_by_one (h : (S \ L).card ≤ 1) (k : ℕ) :
    Separates (S.powersetCard k) L := by
  intro T ht U hu he
  obtain ⟨ht,hk⟩ := mem_powersetCard.mp ht
  obtain ⟨hu,hu'⟩ := mem_powersetCard.mp hu
  change T ∩ L = U ∩ L at he
  by_contra hn
  have hh {T U : Finset I} (hne : T ≠ U) (hk : T.card = U.card) : (T \ U).Nonempty :=
    nonempty_iff_ne_empty.mpr fun hf =>
      hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp hf) hk.ge)
  obtain ⟨i,hi⟩ := hh hn (hk.trans hu'.symm)
  obtain ⟨j,hj⟩ := hh (Ne.symm hn) (hu'.trans hk.symm)
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have h₁ : i ∈ S \ L := mem_sdiff.mpr ⟨ht hi,fun hl =>
    hi' (mem_inter.mp (he ▸ mem_inter.mpr ⟨hi,hl⟩ : i ∈ U ∩ L)).1⟩
  have h₂ : j ∈ S \ L := mem_sdiff.mpr ⟨hu hj,fun hl =>
    hj' (mem_inter.mp (he.symm ▸ mem_inter.mpr ⟨hj,hl⟩ : j ∈ T ∩ L)).1⟩
  exact hj' ((card_le_one_iff.mp h h₁ h₂) ▸ hi)

theorem one_omission (hk : 0 < k) (hn : k < S.card)
    (h : Separates (S.powersetCard k) L) : (S \ L).card ≤ 1 := by
  by_contra! h₂
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h₂
  obtain ⟨hi,h₁⟩ := mem_sdiff.mp hi
  obtain ⟨hj,h₂⟩ := mem_sdiff.mp hj
  have hc : k-1 ≤ ((S.erase i).erase j).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi]
    omega
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hc
  have h₃ : T ⊆ S := ht.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hi' : i ∉ T := fun ha => notMem_erase i S (mem_erase.mp (ht ha)).2
  have hj' : j ∉ T := fun ha => notMem_erase _ _ (ht ha)
  have hc' (u : I) (hu : u ∈ S) (hv : u ∉ T) : insert u T ∈ S.powersetCard k :=
    mem_powersetCard.mpr ⟨insert_subset hu h₃,by rw [card_insert_of_notMem hv]; omega⟩
  have heq : insert i T = insert j T := by
    apply h (hc' _ hi hi') (hc' _ hj hj')
    change insert i T ∩ L = insert j T ∩ L
    ext x
    simp only [mem_inter,mem_insert]
    grind
  exact hi' ((mem_insert.mp (heq ▸ mem_insert_self _ _ : i ∈ insert j T)).resolve_left hij)

theorem separates_level (hk : 0 < k) (hn : k < S.card) :
    Separates (S.powersetCard k) L ↔ (S \ L).card ≤ 1 :=
  ⟨one_omission hk hn,fun h => separated_by_one h _⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
