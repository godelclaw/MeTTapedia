import Mathlib.Combinatorics.Hall.Finite
import Mettapedia.Combinatorics.WitnessRigidity.LabelReciprocal

/-!
# Simultaneously reserving distinct representatives for all label requests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

structure Representatives (F : K → Finset Y) (J : Finset K) (d : Y)
    (R : L → Finset Y) : Prop where
  size : ∀ a, (R a).card ≤ J.card
  separate : ∀ ⦃a b⦄, a ≠ b → Disjoint (R a) (R b)
  meets : ∀ j ∈ J, ∀ a, ∃ y ∈ R a, y ∈ F j ∧ y ≠ d

variable [Fintype L]

theorem Light.hall (h : Light F (Fintype.card L) J) (hd : ∀ j ∈ J, d ∈ F j)
    (s : Finset (↥J × L)) :
    s.card ≤ (s.biUnion (fun p => (F p.1.val).erase d)).card := by
  let T := s.biUnion (fun p => (F p.1.val).erase d)
  let U := s.image (fun p => p.1.val)
  have hs : U ⊆ J := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact p.1.property
  have he (j : K) (hj : j ∈ U) : (F j).card ≤ T.card + 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have hh : (F p.1.val).erase d ⊆ T := fun _ hy => mem_biUnion.mpr ⟨p,hp,hy⟩
    have hl := card_le_card hh
    rw [card_erase_of_mem (hd _ p.1.property)] at hl
    omega
  have hu := (h.sub hs).count (Nat.succ_pos T.card)
    (fun j hj => card_pos.mpr ⟨d,hd j (hs hj)⟩) he
  let e : ↥s → ↥U × L := fun p => (⟨p.val.1.val,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩,p.val.2)
  have hi : Function.Injective e := by
    intro p z hh
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x => x.1.val) hh))
      (congrArg (fun x : ↥U × L => x.2) hh))
  have hb := Fintype.card_le_of_injective e hi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hb
  exact hb.trans (Nat.le_of_lt_succ hu)

theorem Light.representatives (h : Light F (Fintype.card L) J) (hd : ∀ j ∈ J, d ∈ F j) :
    ∃ R : L → Finset Y, Representatives F J d R := by
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun p : ↥J × L => (F p.1.val).erase d)).mp (h.hall hd)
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
