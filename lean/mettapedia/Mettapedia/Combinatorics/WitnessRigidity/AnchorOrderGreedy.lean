import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOrbit

/-!
# A partition of groups with all excess removable from one group
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

def whole (g : I → H) (T s : Finset I) :=
  ∀ i ∈ s, ∀ j ∈ T, g i = g j → j ∈ s

theorem balance [Nonempty H] (g : I → H) (T : Finset I) :
    ∃ (s u : Finset I) (a : H), s ⊆ T ∧ u ⊆ T \ s ∧ whole g T s ∧
      (∀ i ∈ u, g i = a) ∧ ((T \ s) \ u).card = s.card := by
  let L := T.powerset.filter fun s => whole g T s ∧ 2*s.card ≤ T.card
  have he : ∅ ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [whole]⟩
  obtain ⟨s,hs,hm⟩ := exists_max_image L Finset.card ⟨∅,he⟩
  obtain ⟨hst,hw,hl⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hst
  have larger (t : Finset I) (ht : t ⊆ T) (hg : whole g T t) (hb : s.card < t.card) :
      T.card ≤ t.card + s.card := by
    have hh : ¬ 2*t.card ≤ T.card :=
      fun h => hb.not_ge (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ht,hg,h⟩))
    have hc : whole g T (T \ t) := by
      intro i hi j hj hij
      exact mem_sdiff.mpr ⟨hj,fun h => (mem_sdiff.mp hi).2 (hg _ h _ (mem_sdiff.mp hi).1 hij.symm)⟩
    have hd := card_sdiff_add_card_eq_card ht
    have hu := hm (T \ t) (mem_filter.mpr
      ⟨mem_powerset.mpr sdiff_subset,hc,by omega⟩)
    omega
  have hd := card_sdiff_add_card_eq_card hsub
  rcases (T \ s).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,card_empty] at hd
    exact ⟨s,∅,Classical.arbitrary H,hsub,empty_subset _,hw,by simp,by simp [h]; omega⟩
  let B := (T \ s).filter (fun j => g j = g i)
  have hh : whole g T (s ∪ B) := by
    intro j hj k hk he
    rcases mem_union.mp hj with hj|hj
    · exact mem_union_left _ (hw j hj k hk he)
    by_cases h : k ∈ s
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hk,h⟩,he.symm.trans (mem_filter.mp hj).2⟩)
  have hb : B ⊆ T \ s := filter_subset _ _
  have hn : Disjoint s B :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb h')).2 h
  have hj : 0 < B.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have ha := larger (s ∪ B) (union_subset hsub (hb.trans sdiff_subset)) hh
    (by rw [card_union_of_disjoint hn]; omega)
  rw [card_union_of_disjoint hn] at ha
  obtain ⟨u,hu,hu'⟩ := exists_subset_card_eq (show T.card - 2*s.card ≤ B.card by omega)
  have hf := card_sdiff_add_card_eq_card (hu.trans hb)
  exact ⟨s,u,g i,hsub,hu.trans hb,hw,fun j h => (mem_filter.mp (hu h)).2,by omega⟩

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
