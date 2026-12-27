import Mettapedia.Combinatorics.WitnessRigidity.BinaryRealizationExact

/-!
# Extending a column basis across a rectangular table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
open Finset Matrix MvPolynomial PrimitiveRows WideMinors LaminarMinors GenericCompletion ReachableRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K}
  {B : Table a J K} {e : s ≃ Fin a}

theorem extend_list [Fintype J] (room : a ≤ r) (width : r ≤ Fintype.card J)
    {k : Fin a → J} (inj : Function.Injective k) :
    ∃ (j : Fin r → J) (c : Fin a → Fin r), Function.Injective j ∧
      Function.Injective c ∧ k = j ∘ c := by
  have le : (univ.image k).card ≤ r := by
    rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  obtain ⟨t,sub,card⟩ := Finset.exists_superset_card_eq le width
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans card)).symm
  let j : Fin r → J := fun i => (f i).val
  have incl : Set.range k ⊆ Set.range j := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨l,hl⟩ := f.surjective ⟨k i,sub (mem_image_of_mem k (mem_univ i))⟩
    exact ⟨l,congrArg Subtype.val hl⟩
  obtain ⟨c,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp incl
  exact ⟨j,c,fun _ _ h => f.injective (Subtype.ext h),inj.of_comp,rfl⟩

theorem extend_basis (e : s ≃ Fin a) (B : Table a J K) (h : ∀ i : s, D i.val = B (e i))
    (inj : Function.Injective j) {c : Fin a → Fin r} (hc : Function.Injective c)
    (ne : minors B (j ∘ c) ≠ 0) : minors (hybrid s D) j ≠ 0 := by
  have card : s.card = a := by simpa using Fintype.card_congr e
  apply (positive inj).mpr
  refine ⟨univ.image c,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
    (free_iff e B h hc).mpr ne⟩⟩
  rw [card_image_of_injective _ hc,card_univ,Fintype.card_fin,card]

theorem extend_large [Fintype J] (width : r ≤ Fintype.card J)
    (e : s ≃ Fin a) (B : Table a J K) (h : ∀ i : s, D i.val = B (e i))
    (big : Large B) : Large (hybrid s D) := by
  have room : a ≤ r := by
    have card : s.card = a := by simpa using Fintype.card_congr e
    simpa [card] using card_le_univ s
  obtain ⟨k,hk⟩ := big
  obtain ⟨j,c,inj,hc,rfl⟩ := extend_list room width (distinct hk)
  exact ⟨j,extend_basis e B h inj hc hk⟩

theorem place (room : a ≤ r) (B : Table a J K)
    (bits : ∀ i, binary (B i)) (one : 0 < a → ∃ i, B i = 1) :
    ∃ (s : Finset (Fin r)) (D : Table r J K) (e : s ≃ Fin a),
      Anchored s D ∧ (∀ i : s, D i.val = B (e i)) ∧ s.card = a := by
  obtain ⟨s,_,card⟩ := exists_subset_card_eq
    (show a ≤ (univ : Finset (Fin r)).card by simpa)
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans card)
  let w := fun i : s => B (e i)
  refine ⟨s,pad w,e,⟨?_,?_⟩,pad_row w,card⟩
  · intro i hi
    rw [show pad w i = w ⟨i,hi⟩ from pad_row w ⟨i,hi⟩]
    exact bits _
  intro ne
  obtain ⟨l,hl⟩ := one (card ▸ card_pos.mpr ne)
  obtain ⟨i,rfl⟩ := e.surjective l
  exact ⟨i.val,i.property,(pad_row w i).trans hl⟩

end Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
