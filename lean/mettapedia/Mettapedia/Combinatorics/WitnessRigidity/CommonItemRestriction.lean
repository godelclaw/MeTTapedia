import Mettapedia.Combinatorics.WitnessRigidity.CommonItemSlice

/-!
# Counting the boxes that can survive a two-player restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I J U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {A : J → I → Letter U → Prop} {t : Finset J}

open BinaryCut

theorem pair_lower (h : Tiles hit univ t A) {p q : I} (ne : p ≠ q)
    {r : Finset J} (sub : r ⊆ t)
    (keep : ∀ j ∈ t, (∀ i, i ≠ p → i ≠ q → A j i full) → j ∈ r) :
    2 ^ Fintype.card U - 1 ≤ r.card := by
  rw [← section_rank (U := U) ℚ,← Fintype.card_coe]
  apply partition_rank
  let L := fun (j : ↥r) (x : Left U) =>
    A j.val p (word x.2.val) ∧ ∀ i, i ≠ p → i ≠ q → A j.val i full
  let D := fun (j : ↥r) (y : Right U) => A j.val q (word y.1.val)
  apply certify L D
  · intro x y
    rw [pair_hit ne,h.right _ (live_all _)]
    constructor
    · rintro ⟨j,hj,b⟩
      have a := (on_pair ne x y j).mp b
      exact ⟨⟨j,keep j hj a.1.2⟩,a⟩
    rintro ⟨j,b⟩
    exact ⟨j.val,sub j.property,(on_pair ne x y j.val).mpr b⟩
  intro _ j k x y a b c d
  exact Subtype.ext (h.unique _ (live_all _) _ (sub j.property) _ (sub k.property)
    ((on_pair ne x y _).mpr ⟨a,b⟩) ((on_pair ne x y _).mpr ⟨c,d⟩))

omit [DecidableEq I] [Fintype U] [DecidableEq U] in
theorem excludes [DecidableEq J] (h : Tiles hit univ t A) {c : J}
    (hc : c ∈ t) (ac : On A c center) (j : ↥(t.erase c)) :
    ∃ i, ¬ A j.val i full := by
  by_contra! e
  obtain ⟨ne,hj⟩ := mem_erase.mp j.property
  exact ne (h.unique center (center_live _) _ hj c hc e ac)

/-- Each noncentral box is assigned to one player where it excludes the full letter. -/
theorem charges [Nonempty U] [DecidableEq J] (h : Tiles hit univ t A) :
    ∃ n : I → ℕ, (∑ i, n i) + 1 = t.card ∧
      ∀ p q, p ≠ q → 2 ^ Fintype.card U - 1 ≤ n p + n q + 1 := by
  obtain ⟨c,hc,ac⟩ := (h.right _ (center_live _)).mp center_hit
  choose owner out using excludes h hc ac
  let S := fun i => univ.filter fun j : ↥(t.erase c) => owner j = i
  refine ⟨fun i => (S i).card,?_,?_⟩
  · have eq := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := owner)
      (fun _ _ => mem_univ _)
    dsimp only [S]
    rw [← eq,card_univ,Fintype.card_coe,card_erase_add_one hc]
  intro p q ne
  let r := insert c ((S p ∪ S q).image Subtype.val)
  have sub : r ⊆ t := by
    refine insert_subset hc (image_subset_iff.mpr fun j _ => ?_)
    exact (mem_erase.mp j.property).2
  have bound : r.card ≤ (S p).card + (S q).card + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      (card_image_le.trans (card_union_le ..)) _)
  refine (pair_lower h ne sub ?_).trans bound
  intro j hj a
  by_cases e : j = c
  · exact mem_insert.mpr (.inl e)
  let z : ↥(t.erase c) := ⟨j,mem_erase.mpr ⟨e,hj⟩⟩
  refine mem_insert.mpr (.inr (mem_image.mpr ⟨z,?_,rfl⟩))
  by_cases ep : owner z = p
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ep⟩)
  have eq : owner z = q := by
    by_contra f
    exact out z (a (owner z) ep f)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq⟩)

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
