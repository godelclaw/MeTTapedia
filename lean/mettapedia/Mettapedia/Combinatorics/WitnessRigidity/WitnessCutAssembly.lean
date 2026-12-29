import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutLoad

/-!
# Assembling an interface from possibly overlapping supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {D : Finset I → Prop} {V : Finset I}

inductive Built (D : Finset I → Prop) : Finset I → Prop where
  | small {U : Finset I} : D U → U.card ≤ 1 → Built D U
  | pair {U V : Finset I} : D (U ∪ V) → Built D U → Built D V →
      U.card < (U ∪ V).card → V.card < (U ∪ V).card → Built D (U ∪ V)

theorem Built.good (h : Built D U) : D U := by cases h <;> assumption

theorem Built.combine (h : D (U ∪ V)) (hu : Built D U) (hv : Built D V) :
    Built D (U ∪ V) := by
  by_cases hh : U.card < (U ∪ V).card
  · by_cases he : V.card < (U ∪ V).card
    · exact .pair h hu hv hh he
    rwa [← eq_of_subset_of_card_le subset_union_right (le_of_not_gt he)]
  rwa [← eq_of_subset_of_card_le subset_union_left (le_of_not_gt hh)]

theorem Built.all (h : ∀ X ⊆ U, D X) : Built D U := by
  induction U using Finset.induction_on with
  | empty => exact .small (h _ (by simp)) (by simp)
  | @insert i U hi ih =>
    rw [← singleton_union]
    apply Built.combine
    · rw [singleton_union];exact h _ (by simp)
    · exact .small (h _ (singleton_subset_iff.mpr (mem_insert_self _ _))) (by simp)
    exact ih fun X hx => h _ (hx.trans (subset_insert _ _))

theorem Built.splits [Fintype I] (h : Built D univ) : Splits (Built D) where
  full := h
  split U hu hc := by
    cases hu with
    | small _ hh => omega
    | @pair V W _ hv hw hv' hw' => exact ⟨V,W,hv,hw,hv',hw',Subset.rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
