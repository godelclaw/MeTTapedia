import Mettapedia.Combinatorics.WitnessRigidity.TriggerLetter

/-!
# Prescribing both directed intersections on a suffix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

def MeetAt (x y : Pair I) (i : I) := x i = some true ∧ y i = some false

def Realizes (S T : Finset I) (x y : Pair I) :=
  ∀ j ∈ S, (MeetAt x y j ↔ j ∈ T) ∧ ¬ MeetAt y x j

def side (X : Finset (Pair I)) (S : Finset I) (i : I) (b : Option Bool) :=
  X.filter fun x => letter X S i x = b

theorem side_self (S : Finset I) (i : I) (h : x ∈ X) :
    x ∈ side X S i (letter X S i x) := mem_filter.mpr ⟨h,rfl⟩

theorem Realizes.change (h : Realizes S T x y) {z : Pair I} (he : Same S y z) :
    Realizes S T x z := by
  intro j hj
  simpa only [MeetAt,he j hj] using h j hj

theorem Realizes.extend (h : Realizes S T x y)
    (hi : MeetAt x y i ↔ i ∈ T) (hr : ¬ MeetAt y x i) :
    Realizes (insert i S) T x y := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact ⟨hi,hr⟩
  exact h _ hj

/-- At a demanded site replace the current witness by its companion.
Only the unread suffix has to be retained. -/
theorem lift_one (hx : x ∈ X) (hy : y ∈ side X S i (letter X S i x))
    (ht : i ∈ T → letter X S i x = some true) (hr : Realizes S T x y) :
    ∃ z ∈ X, Realizes (insert i S) T x z := by
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  by_cases hi : i ∈ T
  · have h₁ := (colored (ht hi)).1
    obtain ⟨z,hz,hs,h₂⟩ := (colored (he.trans (ht hi))).2
    exact ⟨z,hz,(hr.change hs).extend (iff_of_true ⟨h₁,h₂⟩ hi) (by simp [MeetAt,h₁])⟩
  exact ⟨y,hy,hr.extend (iff_of_false (fun h => no_cross hy he.symm h.1 h.2) hi)
    (fun h => no_cross hx he h.1 h.2)⟩

theorem moves (hx : x ∈ X) :
    letter X S i x = x i ∨ (x i = some true ∧ letter X S i x = none) ∨
      (x i = none ∧ letter X S i x = some false) := by
  by_cases ht : Twin X S i x
  · exact .inl (ite_eq_left ht)
  have he := mt (own (S := S) (i := i) hx) ht
  cases h : x i with
  | none => simp [letter,ht,h]
  | some b => cases b <;> simp_all [letter]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
