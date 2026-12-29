import Mettapedia.Combinatorics.WitnessRigidity.LabelTight

/-!
# Hall representatives at the reciprocal boundary
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L]

theorem Tight.hall (h : Tight F (Fintype.card L) J) (hi : Function.Injective F)
    (hq : 0 < Fintype.card L)
    (s : Finset (↥J × L)) :
    s.card ≤ (s.biUnion (fun p => (F p.1.val).erase d)).card := by
  let T := s.biUnion (fun p => (F p.1.val).erase d)
  let U := s.image (fun p => p.1.val)
  have hs : U ⊆ J := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact p.1.property
  have hu : U.card * Fintype.card L < T.card + 1 := by
    by_cases hn : U.Nonempty
    · have hh : U.biUnion F ⊆ insert d T := by
        intro y hy
        obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hy
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        by_cases he : y = d
        · exact mem_insert.mpr (Or.inl he)
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,hp,mem_erase.mpr ⟨he,hf⟩⟩)
      exact ((h.sub hs).union hq hi hn).trans_le ((card_le_card hh).trans (card_insert_le _ _))
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,zero_mul]
    exact Nat.succ_pos _
  let e : ↥s → ↥U × L := fun p => (⟨p.val.1.val,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩,p.val.2)
  have hi : Function.Injective e := by
    intro p z hh
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x => x.1.val) hh))
      (congrArg (fun x : ↥U × L => x.2) hh))
  have hb := Fintype.card_le_of_injective e hi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hb
  exact hb.trans (Nat.le_of_lt_succ hu)

theorem Tight.representatives (h : Tight F (Fintype.card L) J) (hi : Function.Injective F)
    (hq : 0 < Fintype.card L) :
    ∃ R : L → Finset Y, Representatives F J d R := by
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun p : ↥J × L => (F p.1.val).erase d)).mp (h.hall hi hq)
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
