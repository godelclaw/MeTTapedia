import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceFree

/-!
# Attaining all prices with fixed positions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
variable {k d : ℕ}
variable [Nonempty J] [Nonempty B]

omit [Nonempty J] in
theorem short_list (h : k < Fintype.card J) (hk : 0 < k)
    (hd : Fintype.card J * Fintype.card B + 1 ≤ d + k * Fintype.card B) :
    Affordable J B k d := by
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset J)) (by simpa using h.le)
  obtain ⟨b⟩ := ‹Nonempty B›
  let l := t ×ˢ ({b} : Finset B)
  let a := (univ \ t) ×ˢ (univ : Finset B)
  let s : Finset (Site J B) := insert (.inl ()) (a.image Sum.inr)
  have hl : l.card = k := by simp [l,ht]
  have hs : Spans s l := by
    intro j hj
    by_cases hm : j ∈ t
    · exact ⟨b,by simp [l,hm]⟩
    exact False.elim (hj (fun i => mem_insert_of_mem
      (mem_image_of_mem Sum.inr (show (j,i) ∈ a by simp [a,hm]))))
  have he : Enough s k := ⟨⟨l,hl.le,hs,.inl (mem_insert_self ..)⟩,
    fun _ => backup_one hk (one_complete hs (hl.trans_lt h))⟩
  apply sufficient he
  refine (card_insert_le ..).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
  rw [show a.card = (Fintype.card J - k) * Fintype.card B by
    simp [a,card_sdiff_of_subset,ht],Nat.sub_mul]
  have hm := Nat.mul_le_mul_right (Fintype.card B) h.le
  omega

theorem long_list (h : Fintype.card J ≤ k) (hk : 0 < k) (hd : 0 < d)
    (hr : Fintype.card B + 1 ≤ d + k) : Affordable J B k d := by
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset B))
    (show min k (Fintype.card B) ≤ univ.card from by simp)
  have hh : 0 < t.card := by rw [ht]; exact lt_min hk Fintype.card_pos
  obtain ⟨b,hb⟩ := card_pos.mp hh
  obtain ⟨j⟩ := ‹Nonempty J›
  let s : Finset (Site J B) := insert (.inl ()) ((univ \ t).map (cell j))
  obtain ⟨a,hs,ha,_⟩ := representatives s h
  let l := ({j} : Finset J) ×ˢ t
  have he : Enough s k := by
    refine ⟨⟨a,hs,ha,.inl (mem_insert_self ..)⟩,fun _ =>
      ⟨l,by simp [l,ht],j,⟨b,by simp [l,hb]⟩,?_⟩⟩
    intro i hi
    by_cases hm : i ∈ t
    · simp [l,hm]
    exact False.elim (hi (mem_insert_of_mem
      (mem_map.mpr ⟨i,by simp [hm],rfl⟩)))
  apply sufficient he
  refine (card_insert_le ..).trans ?_
  rw [card_map,card_sdiff_of_subset (subset_univ _),card_univ,ht]
  omega

omit [Nonempty J] [Nonempty B] in
theorem frontier (hm : 2 ≤ Fintype.card J) (hr : 2 ≤ Fintype.card B) :
    Affordable J B k d ↔ Bounds (Fintype.card J) (Fintype.card B) k d := by
  let _ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  refine ⟨necessary hm hr,?_⟩
  rintro ⟨hk,ha|⟨hd,hb,hs⟩⟩
  · exact sufficient (free ha) (by simp)
  rcases le_or_gt (Fintype.card J) k with h|h
  · exact long_list h hk hd hb
  exact short_list h hk hs

omit [Nonempty J] [Nonempty B] in
theorem price_one (hm : 2 ≤ Fintype.card J) (hr : 2 ≤ Fintype.card B) :
    Affordable J B 1 d ↔ Fintype.card J * Fintype.card B + 1 ≤ d + Fintype.card B := by
  rw [frontier hm hr,Bounds,one_mul]
  have hh := Nat.mul_le_mul_right (Fintype.card B) hm
  omega

omit [Nonempty J] [Nonempty B] in
theorem no_reads (hm : 2 ≤ Fintype.card J) (hr : 2 ≤ Fintype.card B) :
    Affordable J B k 0 ↔ Fintype.card J + Fintype.card B ≤ k + 1 := by
  rw [frontier hm hr,Bounds]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
