import Mettapedia.Combinatorics.WitnessRigidity.PairGroundOverlap

/-!
# A threshold for a complete family to be transversal-critical
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : Finset I → Finset I}

theorem Rows.collision (h : Rows G C t D) (hg : G = (core G).powersetCard t)
    (hu : t < (core G).card) (hx : X.card ≤ t) (hc : Cover (G.image C) X) :
    (core G).card ≤ t + excess G C := by
  let S := X ∩ core G
  have hh : S.card < t := by
    by_contra! h'
    have he : S = X := eq_of_subset_of_card_le inter_subset_left (hx.trans h')
    have ha : S ∈ G := by
      rw [hg]
      exact mem_powersetCard.mpr ⟨inter_subset_right,le_antisymm ((congrArg card he).le.trans hx) h'⟩
    rw [he] at ha
    obtain ⟨i,hi,hi'⟩ := hc _ (mem_image_of_mem C ha)
    exact disjoint_left.mp (h.disj _ ha) hi hi'
  have hl : link G S ⊆ touched G C X := by
    intro A ha
    obtain ⟨ha,hs⟩ := mem_link.mp ha
    obtain ⟨i,hi,hi'⟩ := hc _ (mem_image_of_mem C ha)
    have hn : i ∉ core G := fun h' => disjoint_left.mp (h.disj _ ha)
      (hs (mem_inter.mpr ⟨hi,h'⟩)) hi'
    exact mem_filter.mpr ⟨ha,i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hi',hn⟩,hi⟩⟩
  have hw := (PairGround.extensions hg inter_subset_right hh hu).trans
    ((card_le_card hl).trans (touched_bound G C X))
  have hz : S.card + (X \ core G).card = X.card := card_inter_add_card_sdiff _ _
  unfold S at *
  omega

theorem Rows.critical (h : Rows G C t (t+d)) (ht : 0 < t)
    (hg : G = (core G).powersetCard t) (hu : t + excess G C < (core G).card) :
    Critical (G.image C) t d := by
  refine ⟨?_,?_,fun X hx hc => hu.not_ge (h.collision hg (by omega) hx hc),?_⟩
  · intro E he
    obtain ⟨A,ha,rfl⟩ := mem_image.mp he
    apply Nonempty.mono (h.forced ht hg ha)
    rw [← card_pos,card_sdiff_of_subset (in_core ha),h.size A ha]
    omega
  · intro E he
    obtain ⟨A,ha,rfl⟩ := mem_image.mp he
    have := h.budget _ ha
    omega
  intro E he
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  exact ⟨A,(h.size _ ha).le,h.deleted ha⟩

theorem Rows.second_eq (h : Rows G C t D) (ht : 0 < t)
    (hg : G = (core G).powersetCard t) (hu : t < (core G).card) :
    core (G.image C) = span G C := by
  refine Subset.antisymm (second_sub ..) ?_
  intro i hi
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hi
  rcases mem_union.mp hx with hx|hx
  · have hh := in_core ha hx
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq
      (show t ≤ ((core G).erase i).card by rw [card_erase_of_mem hh]; omega)
    have hz : B ∈ G := by
      rw [hg]
      exact mem_powersetCard.mpr ⟨hb.trans (erase_subset ..),hc⟩
    exact mem_core.mpr ⟨_,mem_image_of_mem C hz,h.forced ht hg hz
      (mem_sdiff.mpr ⟨hh,fun he => notMem_erase i _ (hb he)⟩)⟩
  exact mem_core.mpr ⟨_,mem_image_of_mem C ha,hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
