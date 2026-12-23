import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceForced

/-!
# An adversary that leaves every unfinished block possible
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {x : Data J B}
theorem next_reply (h : OpenRows s x) (hc : x (.inl ()) = false) (i : Site J B) :
    ∃ y, Matches s x y ∧ OpenRows (insert i s) y ∧ y (.inl ()) = false := by
  by_cases hi : i ∈ s
  · exact ⟨x,fun _ _ => rfl,by rw [insert_eq_of_mem hi]; exact h,hc⟩
  cases i with
  | inl a =>
    refine ⟨x,fun _ _ => rfl,?_,hc⟩
    simpa [OpenRows,Complete] using h
  | inr w =>
    rcases w with ⟨j,b⟩
    have he (t : J) (ht : t ≠ j) :
        Complete (insert (.inr (j,b)) s) t ↔ Complete s t := by simp [Complete,ht]
    by_cases hj : Complete (insert (.inr (j,b)) s) j
    · let y := Function.update x (Sum.inr (j,b)) false
      refine ⟨y,?_,?_,by simp [y,hc]⟩
      · intro a ha
        exact Function.update_of_ne (show a ≠ Sum.inr (j,b) by rintro rfl; contradiction) _ _
      intro t
      by_cases ht : t = j
      · subst t
        have hn : ¬live y j := fun hh => by simpa [y] using hh b
        simp [hn,hj]
      have ht' : live y t ↔ live x t := by simp [live,y,ht]
      rw [ht',he t ht,h t]
    refine ⟨x,fun _ _ => rfl,?_,hc⟩
    intro t
    by_cases ht : t = j
    · subst t
      have hh : ¬Complete s j := fun he => hi (he b)
      rw [h j]; simp [hj,hh]
    rw [he t ht,h t]

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
