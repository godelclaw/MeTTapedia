import Mettapedia.Combinatorics.WitnessRigidity.SharedNotBudget

/-!
# Two independent sets of input bits and a shared set of answers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
open Finset InversionBatches SharedNot
open scoped Classical

variable {A B T J : Type*}

noncomputable section

variable [Fintype A] [Fintype B] {u : T → A} {v : T → B}
    {x y : Finset A × Finset B} {w : Option (Option T)} {n k : ℕ}

abbrev Label (T : Type*) := Option (Option T)
abbrev Cube (A B : Type*) := Finset A × Finset B

/-- At the two extremes there is a separate answer. At the middle all
ordinary answers are available. Outside the two faces all ordinary
answers remain available, making each validity region order convex. -/
def Valid (u : T → A) (v : T → B) (x : Cube A B) : Label T → Prop
  | none => x = ⊥
  | some none => x = ⊤
  | some (some t) => (u t ∈ x.1 ∨ x.2 ≠ ∅) ∧ (v t ∉ x.2 ∨ x.1 ≠ univ)

theorem convex (u : T → A) (v : T → B) (w : Label T) :
    Between (fun x => Valid u v x w) := by
  intro x y z hxy hyz hx hz
  rcases w with _|(_|t)
  · exact le_bot_iff.mp (hyz.trans (le_of_eq hz))
  · exact top_le_iff.mp ((ge_of_eq hx).trans hxy)
  · constructor
    · rcases hx.1 with h|h
      · exact Or.inl (hxy.1 h)
      · exact Or.inr fun e => h (le_bot_iff.mp (hxy.2.trans e.le))
    · rcases hz.2 with h|h
      · exact Or.inl fun he => h (hyz.2 he)
      · exact Or.inr fun e => h (eq_univ_of_forall fun i => hyz.1 (by rw [e];simp))

theorem total (hu : Function.Surjective u) (hv : Function.Surjective v)
    (x : Cube A B) : ∃ w, Valid u v x w := by
  by_cases h : x.1 = univ
  · by_cases e : x.2 = univ
    · exact ⟨some none,Prod.ext h e⟩
    obtain ⟨b,hb⟩ := not_forall.mp (mt eq_univ_of_forall e)
    obtain ⟨t,rfl⟩ := hv b
    exact ⟨some (some t),Or.inl (by rw [h];simp),Or.inl hb⟩
  by_cases e : x.1 = ∅
  · by_cases he : x.2 = ∅
    · exact ⟨none,Prod.ext e he⟩
    obtain ⟨a,_⟩ := not_forall.mp (mt eq_univ_of_forall h)
    obtain ⟨t,_⟩ := hu a
    exact ⟨some (some t),Or.inr he,Or.inr h⟩
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr e
  obtain ⟨t,rfl⟩ := hu a
  exact ⟨some (some t),Or.inl ha,Or.inr h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
