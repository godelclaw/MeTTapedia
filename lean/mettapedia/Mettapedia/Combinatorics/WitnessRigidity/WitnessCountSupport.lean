import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountBasis

/-!
# A single output uses at most one more input wire than binary gates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S T : Pool X} {f g h : X → Bool}

theorem Stage.cone (h : Stage S T n) {F : Pool X} (hf : F ⊆ T) :
    ∃ U ⊆ S, U.card ≤ F.card + n ∧ Determines U F := by
  induction h with
  | stop => exact ⟨_,hf,le_rfl,fun _ _ h => h⟩
  | @step S T f g n φ h₁ h₂ _ ih =>
    obtain ⟨U,hu,hc,hd⟩ := ih hf
    let d := gate φ f g
    have hh : U.erase d ⊆ S := by
      intro p hp
      exact (mem_insert.mp (hu (mem_erase.mp hp).2)).resolve_left (mem_erase.mp hp).1
    by_cases he : d ∈ U
    · have hdet : Determines ({f} ∪ {g}) {d} := by
        intro x y ha p hp
        obtain rfl := mem_singleton.mp hp
        exact congrArg₂ φ (ha f (by simp)) (ha g (by simp))
      refine ⟨_,union_subset (union_subset (singleton_subset_iff.mpr h₁)
        (singleton_subset_iff.mpr h₂)) hh,?_,(hdet.under U).trans hd⟩
      have hsize := card_union_le ({f} : Pool X) {g}
      have heq := card_erase_add_one he
      simp only [card_singleton] at hsize
      exact (card_union_le _ _).trans (by omega)
    rw [erase_eq_of_notMem he] at hh
    exact ⟨U,hh,by omega,hd⟩

theorem Full.cone (h : Full S f n) :
    ∃ U ⊆ S, U.card ≤ n+1 ∧ ∀ x y, Agree U x y → f x = f y := by
  obtain ⟨i,T,hi,ht,hf⟩ := h
  obtain ⟨U,hu,hc,hd⟩ := ht.cone (singleton_subset_iff.mpr hf)
  rw [card_singleton] at hc
  refine ⟨U ∩ S,inter_subset_right,(card_le_card inter_subset_left).trans (by omega),?_⟩
  intro x y hh
  apply hd _ f (mem_singleton_self _)
  intro g hg
  rcases mem_union.mp (hu hg) with hm|hm
  · exact hh _ (mem_inter.mpr ⟨hg,hm⟩)
  simp only [constants,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl <;> rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
