import Mettapedia.Combinatorics.WitnessRigidity.TriggerOriented

/-!
# A quantitative loss when two minimal obstructions overlap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {P Q : Finset I → Prop}

def choice (E F : Finset I) (i : I) (T : Finset I) :=
  paint (E.erase i) ((F \ E) ∪ T)

def switches (S E F : Finset I) (i : I) :=
  ((E ∩ F) ∪ (S \ (E ∪ F))).erase i

theorem choice_in (he : E ⊆ S) (hf : F ⊆ S) (hi : i ∈ E)
    (ht : T ⊆ S \ (E ∪ F)) : choice E F i T ∈ cube (S.erase i) := by
  apply paint_in (erase_subset_erase _ he)
  intro j hj
  rw [mem_union] at hj
  rcases hj with hj|hj
  · obtain ⟨h,h'⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨fun h => h' (h.symm ▸ hi),hf h⟩
  obtain ⟨h,h'⟩ := mem_sdiff.mp (ht hj)
  exact mem_erase.mpr ⟨fun heq => h' (mem_union_left _ (heq.symm ▸ hi)),h⟩

theorem choice_other (hi : i ∈ E) (ht : T ⊆ S \ (E ∪ F)) :
    other (switches S E F i) (choice E F i T) = F.erase i := by
  ext j
  have hn : j ∈ T → j ∈ S ∧ j ∉ E ∧ j ∉ F := by
    intro h
    simpa only [mem_sdiff,mem_union,not_or] using ht h
  by_cases hj : j = i
  · subst j
    have hu : i ∉ T := fun h => (hn h).2.1 hi
    simp [choice,mem_other,paint,hi,hu]
  by_cases he : j ∈ E <;> by_cases hf : j ∈ F <;> by_cases hs : j ∈ S <;>
    simp [choice,switches,mem_other,paint,he,hf,hs,hj]
  grind

theorem choice_inj (S E F : Finset I) (i : I) :
    Set.InjOn (choice E F i) ↑(S \ (E ∪ F)).powerset := by
  have he (T : Finset I) (ht : T ∈ (S \ (E ∪ F)).powerset) :
      passive (choice E F i T) \ F = T := by
    rw [choice,passive_paint]
    · ext j
      have hh := mem_powerset.mp ht
      simp only [mem_sdiff,mem_union]
      have hu : j ∈ T → j ∉ F := fun h =>
        fun hf => (mem_sdiff.mp (hh h)).2 (mem_union_right _ hf)
      grind
    intro j hj
    apply mem_compl.mpr
    intro hh
    rcases mem_union.mp hj with hu|hu
    · exact (mem_sdiff.mp hu).2 (mem_erase.mp hh).2
    exact (mem_sdiff.mp (mem_powerset.mp ht hu)).2 (mem_union_left _ (mem_erase.mp hh).2)
  intro T ht U hu h
  rw [← he T ht,h,he U hu]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
