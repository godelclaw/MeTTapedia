import Mettapedia.Combinatorics.WitnessRigidity.PairGroundNeighbors

/-!
# Every missing member of a common region gives an imperfect boundary pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

theorem difference_witness (h : A.card = T.card) (hne : A ≠ T) :
    ∃ x ∈ A, x ∉ T := not_subset.mp fun hs => hne (eq_of_subset_of_card_le hs h.ge)

theorem closer (hx : x ∉ T) (hy : y ∈ T) (hn : y ∉ A) :
    (A ∩ T).card < (replace A x y ∩ T).card := by
  apply card_lt_card
  have hh : A ∩ T ⊆ replace A x y ∩ T := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨fun he => hx (he ▸ ht),hi⟩),ht⟩
  exact (ssubset_iff_of_subset hh).mpr ⟨y,mem_inter.mpr ⟨mem_insert_self ..,hy⟩,
    fun hi => hn (mem_inter.mp hi).1⟩

theorem Rows.boundary (h : Rows G C t D) (ha : A ∈ cluster G C R)
    (ht : T ∈ absent G C t R) :
    ∃ B ∈ costly G C 1, B ⊆ A ∪ T ∧ A ∪ T ⊆ region C B := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
  let L := (cluster G C R).filter fun X => X ⊆ A ∪ T
  have hl : A ∈ L := mem_filter.mpr ⟨ha,subset_union_left⟩
  obtain ⟨X,hx,hmax⟩ := exists_max_image L (fun X => (X ∩ T).card) ⟨_,hl⟩
  obtain ⟨hc,hu⟩ := mem_filter.mp hx
  have hne : X ≠ T := by rintro rfl; contradiction
  obtain ⟨hg,hf,he⟩ := mem_cluster.mp hc
  have hsize := (h.size X hg).trans hk.symm
  obtain ⟨x,hx,hx'⟩ := difference_witness hsize hne
  obtain ⟨y,hy,hy'⟩ := difference_witness hsize.symm hne.symm
  have hyc : y ∈ C X :=
    (mem_union.mp (show y ∈ region C X from he.symm ▸ hs hy)).resolve_left hy'
  have hb := full_link hf hx hyc
  have hsub : replace X x y ⊆ A ∪ T :=
    insert_subset (mem_union_right _ hy) ((erase_subset _ _).trans hu)
  have hsup := h.inclusion hg hf hx hb (subset_insert _ _)
  rw [he] at hsup
  have ha' := (mem_powersetCard.mp (h.cluster_sub _ ha)).1
  refine ⟨_,mem_filter.mpr ⟨hb,?_⟩,hsub,(union_subset ha' hs).trans hsup⟩
  by_contra! hh
  have hf' : defect G C (replace X x y) = 0 := by omega
  have hc' : replace X x y ∈ cluster G C R :=
    mem_cluster.mpr ⟨hb,hf',(h.same hg hf hx hyc hf').symm.trans he⟩
  exact (closer hx' hy hy').not_ge (hmax _ (mem_filter.mpr ⟨hc',hsub⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
