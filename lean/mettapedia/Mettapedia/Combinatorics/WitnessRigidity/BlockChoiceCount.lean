import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceModel

/-!
# Multiplicity comes from full blocks or from the shared switch
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*}
theorem some_ok [Nonempty B] (x : Data J B) (h : x (.inl ()) = true) (j : J) :
    ∃ b, ok x (j,b) := by
  by_cases ha : live x j
  · obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨b,.inl ha⟩
  simp [live] at ha
  obtain ⟨b,hb⟩ := ha
  exact ⟨b,.inr ⟨hb,h⟩⟩

variable [Fintype J] [Fintype B]

def number (x : Data J B) := (univ.filter (ok x)).card

theorem many [Nonempty B] (x : Data J B) (h : yes x = true) :
    min (Fintype.card J) (Fintype.card B) ≤ number x := by
  rcases (yes_iff x).mp h with hc|⟨j,hj⟩
  · choose a ha using some_ok x hc
    let e : J ↪ J × B := ⟨fun i => (i,a i),fun _ _ he => congrArg Prod.fst he⟩
    have hh : univ.map e ⊆ univ.filter (ok x) := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,ha j⟩
    apply (min_le_left _ _).trans
    simpa [number] using card_le_card hh
  let e : B ↪ J × B := ⟨fun b => (j,b),fun _ _ he => congrArg Prod.snd he⟩
  have hh : univ.map e ⊆ univ.filter (ok x) := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _,.inl hj⟩
  apply (min_le_right _ _).trans
  simpa [number] using card_le_card hh

def onlyBlock (j : J) : Data J B := Sum.elim (fun _ => false) (fun w => decide (w.1 = j))

omit [Fintype J] [Fintype B] in
theorem only_yes (j : J) : yes (onlyBlock (B := B) j) = true :=
  (yes_iff _).mpr (.inr ⟨j,fun b => by simp [onlyBlock]⟩)

omit [Fintype J] [Fintype B] in
theorem only_ok [Nonempty B] (j : J) (w : J × B) : ok (onlyBlock j) w ↔ w.1 = j := by
  simp [onlyBlock,ok,live]

theorem only_number [Nonempty B] (j : J) :
    number (onlyBlock (B := B) j) = Fintype.card B := by
  unfold number
  have he : univ.filter (ok (onlyBlock (B := B) j)) = {j} ×ˢ (univ : Finset B) := by
    ext w
    rcases w with ⟨i,b⟩
    simp [only_ok,eq_comm]
  simp [he]

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
