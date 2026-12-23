import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceAllOnes

/-!
# The price of leaving the shared bit unread
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {l : Finset (J × B)}
theorem row_and_names (h : covers s l) (hc : .inl () ∉ s) (hr : s.card < Fintype.card B) :
    Fintype.card B + (Fintype.card J - 1) ≤ s.card + l.card := by
  obtain ⟨j,hj⟩ := rows_forced h
  choose a ha using all_named h hc hr
  let e : J ↪ Site J B :=
    ⟨fun i => .inr (i,a i),fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)⟩
  let t := (univ.erase j).map e
  have hd : Disjoint (row j) t := by
    apply disjoint_left.mpr
    intro w hw ht
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ht
    exact (mem_erase.mp hi).1 ((mem_row j i (a i)).mp hw)
  have he : row j ∪ t ⊆ s ∪ (l.image Sum.inr) := by
    refine union_subset hj ?_
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    exact mem_union_right _ (mem_image_of_mem Sum.inr (ha i))
  have hh := (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  rwa [card_union_of_disjoint hd,row_card,show t.card = Fintype.card J - 1 by simp [t]] at hh

omit [Fintype J] in
theorem row_and_bit (h : covers s l) (hc : .inl () ∈ s) :
    Fintype.card B + 1 ≤ s.card + l.card := by
  obtain ⟨j,hj⟩ := rows_forced h
  have he : insert (.inl ()) (row j) ⊆ s ∪ (l.image Sum.inr) :=
    insert_subset (mem_union_left _ hc) hj
  have hn : Sum.inl () ∉ row (B := B) j := by simp [row]
  have hh := (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  rwa [card_insert_of_notMem hn,row_card] at hh

theorem cover_bound (h : covers s l) (hj : 2 ≤ Fintype.card J) (hb : 2 ≤ Fintype.card B) :
    0 < l.card ∧ (Fintype.card B + Fintype.card J ≤ l.card + 1 ∨
      (0 < s.card ∧ Fintype.card B + 1 ≤ s.card + l.card)) := by
  have hl : 0 < l.card := by
    obtain ⟨w,hw,_⟩ := h (fun _ => true) (fun _ _ => rfl) ((yes_iff _).mpr (.inl rfl))
    exact card_pos.mpr ⟨w,hw⟩
  refine ⟨hl,?_⟩
  by_cases hc : .inl () ∈ s
  · exact .inr ⟨card_pos.mpr ⟨_,hc⟩,row_and_bit h hc⟩
  by_cases hr : s.card < Fintype.card B
  · have hh := row_and_names h hc hr
    omega
  omega

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
