import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapZero

/-!
# Partitioning into as few as two new tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


omit [Fintype I] in
theorem unused (f : ↥S → Fin r) (hr : 2 ≤ r) (i : I) :
    ∃ x, i ∉ block f x := by
  by_cases h : i ∈ S
  · have hh : ({f ⟨i,h⟩} : Finset _).card < (univ : Finset (Fin r)).card := by simpa
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hh
    exact ⟨x,fun hi => hx (mem_singleton.mpr (block_mem.mp hi).choose_spec.symm)⟩
  exact ⟨⟨0,by omega⟩,fun hi => h (block_mem.mp hi).choose⟩

theorem two (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hr : 2 ≤ r) (f : ↥(sources V) → Fin r)
    (hh : ∀ i j, Deficit (project V (sources V)) i j → f i ≠ f j)
    (hc : ∀ x, (univ.filter fun i => f i = x).card ≤ u)
    (hz : ∀ i ∈ sources V, ∀ j ∈ sources V, ∃ T ∈ V, i ∉ T ∧ j ∉ T) :
    Fits V u r := by
  let A := univ.image (block f)
  have he : Repairs V A := by
    intro i j hd
    have hi := mem_sources.mpr ⟨j,hd⟩
    refine ⟨_,mem_image_of_mem _ (mem_univ (f ⟨i,hi⟩)),block_mem.mpr ⟨hi,rfl⟩,?_⟩
    intro hj
    obtain ⟨hj,hj'⟩ := block_mem.mp hj
    exact hh ⟨i,hi⟩ ⟨j,hj⟩ (project_deficit.mpr hd) hj'.symm
  have hp : Patterns (V ∪ A) := by
    refine ⟨?_,?_,?_⟩
    · intro i j _
      obtain ⟨T,ht,hT⟩ := hv.meets i j
      exact ⟨_,mem_union_left _ ht,hT⟩
    · exact repairs_iff.mp he
    intro i j _
    by_cases hi : i ∈ sources V
    · by_cases hj : j ∈ sources V
      · obtain ⟨T,ht,he⟩ := hz i hi j hj
        exact ⟨_,mem_union_left _ ht,he⟩
      obtain ⟨x,hx⟩ := unused f hr i
      exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_univ x)),hx,
        fun h => hj (block_mem.mp h).choose⟩
    obtain ⟨x,hx⟩ := unused f hr j
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_univ x)),
      fun h => hi (block_mem.mp h).choose,hx⟩
  refine ⟨V ∪ A,subset_union_left,hp.covers hn,?_,?_⟩
  · intro T h
    rcases mem_union.mp h with h|h
    · exact hv.small _ h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact card_image_le.trans (hc x)
  have ht : A.card ≤ r := card_image_le.trans_eq (by simp)
  have := card_union_le V A
  omega
theorem one_block (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hr : 2 ≤ r) (ht : (sources V).card ≤ u) (hh : ¬Nested V) :
    Fits V u r := by
  have ha : Repairs V {sources V} := fun i j hd =>
    ⟨_,mem_singleton_self _,mem_sources.mpr ⟨_,hd⟩,fun h => hh ⟨i,j,hd,h⟩⟩
  obtain ⟨B,hs,hb,hw,hc⟩ := ArrayUpgrade.finish hv hn ha (by simpa)
  rw [card_singleton] at hc
  exact ⟨B,hs,hb,hw,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
