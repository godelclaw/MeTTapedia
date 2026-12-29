import Mettapedia.Combinatorics.WitnessRigidity.LabelSuccinct

/-!
# At unit charge only a column of size at most q can be an individual obstruction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

structure Tight (F : K → Finset Y) (q : ℕ) (J : Finset K) : Prop where
  bound : ∑ j ∈ J, share q (F j) ≤ 1
  large : ∀ j ∈ J, q < (F j).card

theorem Tight.sub (h : Tight F q J) (hs : U ⊆ J) : Tight F q U :=
  ⟨(sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => share_pos _ _)).trans h.bound,
   fun j hj => h.large j (hs hj)⟩

theorem Tight.strict (h : Tight F q J) (hq : 0 < q) (hs : U ⊂ J) : Light F q U := by
  obtain ⟨j,hj,hne⟩ := exists_of_ssubset hs
  have he : 0 < share q (F j) := by
    have := hq.trans (h.large j hj)
    unfold share
    positivity
  have hi : insert j U ⊆ J := insert_subset hj hs.1
  have hh := (h.sub hi).bound
  rw [sum_insert hne] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_left _ he) hh

theorem Tight.distinct (h : Tight F q J) : Tight id q (J.image F) := by
  constructor
  · exact (sum_image_le_of_nonneg (f := share q) (fun _ _ => share_pos _ _)).trans h.bound
  intro S hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  exact h.large j hj

theorem Tight.union (h : Tight F q J) (hq : 0 < q) (hi : Function.Injective F)
    (hj : J.Nonempty) :
    J.card * q < (J.biUnion F).card := by
  let T := J.biUnion F
  have hin (j) (hj : j ∈ J) : F j ⊆ T := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
  have hs (j) (hj : j ∈ J) := hq.trans (h.large j hj)
  obtain ⟨j,hj⟩ := hj
  have ht := (hs j hj).trans_le (card_le_card (hin j hj))
  by_cases hu : ∀ i ∈ J, F i = T
  · have he : J = {j} := eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun k hk => hi ((hu k hk).trans (hu j hj).symm)⟩
    change J.card * q < T.card
    rw [he,card_singleton,one_mul,← hu j hj]
    exact h.large _ hj
  push Not at hu
  obtain ⟨i,hi',he⟩ := hu
  have hl : (F i).card < T.card := card_lt_card ⟨hin i hi',fun h => he (Subset.antisymm (hin i hi') h)⟩
  have hc : ∑ _ ∈ J, (q : ℝ) / T.card < 1 := by
    apply lt_of_lt_of_le _ h.bound
    apply sum_lt_sum
    · exact fun k hk => div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (hs k hk)) (Nat.cast_le.mpr (card_le_card (hin k hk)))
    exact ⟨i,hi',div_lt_div_of_pos_left (Nat.cast_pos.mpr hq)
      (Nat.cast_pos.mpr (hs i hi')) (Nat.cast_lt.mpr hl)⟩
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr ht),one_mul] at hc
  change J.card * q < T.card
  exact_mod_cast hc

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
