import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceLarge

/-!
# One actual promised history is sufficient for every input
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {x : Data J B} {l : Finset (J × B)} {k : ℕ}
def Correct (q : Strategy (Site J B) (Finset (J × B))) (k : ℕ) :=
  ∀ x, yes x = true → (answer q x).card ≤ k ∧ Hits x (answer q x)

variable {q : Strategy (Site J B) (Finset (J × B))}

omit [Fintype J] in
theorem leaf_forces (h : Correct q k) (x : Data J B) :
    Forces (run x q).1.toFinset x (answer q x) := by
  intro y he hy
  have hh := agree q x y fun i hi => (he i (List.mem_toFinset.mpr hi)).symm
  unfold answer
  rw [hh]
  exact (h y hy).2

theorem extract [Nonempty J] [Nonempty B] (h : Correct q k) :
    ∃ x, yes x = true ∧ Enough (run x q).1.toFinset k := by
  rcases le_or_gt (Fintype.card J) k with hu|hu
  · have hy : yes (fun _ : Site J B => true) = true := (yes_iff _).mpr (.inl rfl)
    exact ⟨_,hy,large hu (h _ hy).1 (leaf_forces h _)⟩
  obtain ⟨x,hx,hc,ha⟩ := path q
  obtain ⟨hl,⟨w,hw,_⟩⟩ := h x hx
  have hk := (card_pos.mpr ⟨w,hw⟩).trans_le hl
  refine ⟨x,hx,?_⟩
  rcases ha with ha|ha
  · exact small hu hk hl (leaf_forces h _) hc ha
  exact complete_enough hk ha

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
