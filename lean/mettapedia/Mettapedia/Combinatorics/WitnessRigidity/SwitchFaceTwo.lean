import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceAxes

/-!
# Combining two rectangular arrays at a common input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

abbrev Pair (L R M : Type*) := SwitchMenu.Cube (L × M) (R × M)
abbrev Label (L R M : Type*) := L ⊕ R ⊕ M

variable [Fintype L] [Fintype R] [Fintype M]
    {p : SwitchMenu.Cube (L × M) (R × M)} {t : M} {n : ℕ}

def valid (p : Pair L R M) : Label L R M → Prop
  | .inl i => missing p.1 i
  | .inr (.inl j) => missing p.2ᶜ j
  | .inr (.inr t) => (ready p.1 t ∨ p.2 ≠ ∅) ∧ (ready p.2ᶜ t ∨ p.1 ≠ univ)

theorem convex (w : Label L R M) : Between (fun p => valid p w) := by
  intro x y z hxy hyz hx hz
  rcases w with i|(j|t)
  · exact missing_down hyz.1 hz
  · exact missing_down (compl_subset_compl.mpr hxy.2) hx
  · constructor
    · rcases hx.1 with h|h
      · exact Or.inl (ready_up hxy.1 h)
      · exact Or.inr fun e => h (le_bot_iff.mp (hxy.2.trans e.le))
    · rcases hz.2 with h|h
      · exact Or.inl (ready_up (compl_subset_compl.mpr hyz.2) h)
      · exact Or.inr fun e => h (eq_univ_of_forall fun i => hyz.1 (by rw [e];simp))

omit [Fintype R] in
theorem full [Nonempty L] (t : M) :
    ready (univ : Finset (L × M)) t := active_right _

variable [Nonempty L] [Nonempty R]

theorem total (p : Pair L R M) : ∃ w, valid p w := by
  by_cases h : ∃ i, missing p.1 i
  · obtain ⟨i,hi⟩ := h
    exact ⟨.inl i,hi⟩
  by_cases k : ∃ j, missing p.2ᶜ j
  · obtain ⟨j,hj⟩ := k
    exact ⟨.inr (.inl j),hj⟩
  by_cases he : p.1 = univ
  · obtain ⟨t,ht⟩ := ready_some (not_exists.mp k)
    exact ⟨.inr (.inr t),Or.inl (by rw [he];exact full t),Or.inl ht⟩
  obtain ⟨t,ht⟩ := ready_some (not_exists.mp h)
  exact ⟨.inr (.inr t),Or.inl ht,Or.inr he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
