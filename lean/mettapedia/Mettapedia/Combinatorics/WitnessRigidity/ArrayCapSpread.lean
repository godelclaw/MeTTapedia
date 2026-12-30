import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapSurplus

/-!
# Assigning high-priority objects to different blocks at no loss of capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem spread (S : Finset I) (hs : S.card ≤ r) (hu : 0 < u)
    (ht : Fintype.card I ≤ r*u) :
    ∃ f : I → Fin r, Set.InjOn f S ∧ ∀ x, (univ.filter fun i => f i = x).card ≤ u := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S) ≤ Fintype.card (Fin r) by simpa)
  let a := fun i : ↥S => (e i,(⟨0,hu⟩ : Fin u))
  have ha : Function.Injective a := fun _ _ he => e.injective (congrArg Prod.fst he)
  let T := S.attach.image a
  have hc : T.card = S.card := by unfold T; rw [card_image_of_injective _ ha,card_attach]
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥(Sᶜ : Finset I)) ≤ Fintype.card (↥(Tᶜ : Finset (Fin r × Fin u))) by
      rw [Fintype.card_coe,Fintype.card_coe,card_compl,card_compl,hc,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin]
      omega)
  let f : I → Fin r × Fin u := fun i =>
    if h : i ∈ S then a ⟨i,h⟩ else (g ⟨i,mem_compl.mpr h⟩).val
  have hf : Function.Injective f := by
    intro i j he
    unfold f at he
    split_ifs at he with hi hj hj
    · exact congrArg Subtype.val (ha he)
    · exact (mem_compl.mp (g _).property (he ▸ mem_image_of_mem a (mem_attach _ _))).elim
    · exact (mem_compl.mp (g _).property (he.symm ▸ mem_image_of_mem a (mem_attach _ _))).elim
    exact congrArg Subtype.val (g.injective (Subtype.ext he))
  refine ⟨fun i => (f i).1,?_,?_⟩
  · intro i hi j hj he
    simp only [f,dite_eq_left (show i ∈ S from hi),dite_eq_left (show j ∈ S from hj),a] at he
    exact congrArg Subtype.val (e.injective he)
  intro x
  apply le_trans _ (show (univ : Finset (Fin u)).card ≤ u by simp)
  apply card_le_card_of_injOn (fun i => (f i).2) (fun _ _ => mem_univ _)
  exact fun i hi j hj he => hf (Prod.ext
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
