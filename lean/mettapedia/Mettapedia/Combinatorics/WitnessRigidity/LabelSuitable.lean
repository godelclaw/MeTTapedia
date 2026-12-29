import Mettapedia.Combinatorics.WitnessRigidity.LabelJoin

/-!
# Simultaneous representatives when two-column unions suffice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {S : L → Finset Y} {V : Finset K}

def Suitable (F : K → Finset Y) (J : Finset K) (d : Y) (q : ℕ) :=
  ∀ U ⊆ J, U.card * q ≤ (U.biUnion fun j => (F j).erase d).card

theorem sufficient (h : ∀ j ∈ J, q ≤ ((F j).erase d).card)
    (hu : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      J.card * q ≤ ((F i).erase d ∪ (F j).erase d).card) :
    Suitable F J d q := by
  intro U hs
  by_cases he : 1 < U.card
  · obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp he
    refine (Nat.mul_le_mul_right q (card_le_card hs)).trans
      ((hu i (hs hi) j (hs hj) hne).trans (card_le_card ?_))
    exact union_subset (subset_biUnion_of_mem (fun j => (F j).erase d) hi) (subset_biUnion_of_mem (fun j => (F j).erase d) hj)
  rcases U.eq_empty_or_nonempty with h0|⟨j,hj⟩
  · simp [h0]
  have hc := card_pos.mpr (show U.Nonempty from ⟨j,hj⟩)
  rw [show U.card = 1 by omega,one_mul]
  exact (h j (hs hj)).trans (card_le_card (subset_biUnion_of_mem (fun j => (F j).erase d) hj))

theorem Suitable.hall (h : Suitable F J d (Fintype.card L))
    (s : Finset (↥J × L)) :
    s.card ≤ (s.biUnion (fun p => (F p.1.val).erase d)).card := by
  let T := s.biUnion (fun p => (F p.1.val).erase d)
  let U := s.image (fun p => p.1.val)
  have hs : U ⊆ J := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact p.1.property
  have hu : U.card * Fintype.card L ≤ T.card := by
    refine (h U hs).trans (card_le_card ?_)
    intro y hy
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨p,hp,hf⟩
  let e : ↥s → ↥U × L := fun p => (⟨p.val.1.val,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩,p.val.2)
  have hi : Function.Injective e := by
    intro p z hh
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x => x.1.val) hh))
      (congrArg (fun x : ↥U × L => x.2) hh))
  have hb := Fintype.card_le_of_injective e hi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hb
  exact hb.trans hu

theorem Suitable.representatives (h : Suitable F J d (Fintype.card L)) :
    ∃ R : L → Finset Y, Representatives F J d R := by
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun p : ↥J × L => (F p.1.val).erase d)).mp h.hall
  refine ⟨fun a => univ.image (fun j : ↥J => f (j,a)),?_,?_,?_⟩
  · intro a
    exact card_image_le.trans (by simp)
  · intro a b hab
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,he⟩ := mem_image.mp hz
    exact hab (congrArg Prod.snd (hf he.symm))
  · intro j hj a
    let i : ↥J := ⟨j,hj⟩
    exact ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,(mem_erase.mp (hm (i,a))).symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
