import Mettapedia.Combinatorics.WitnessRigidity.CrossReadReader

/-!
# Partial assignments, signed terms and the all-ones completion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead
open scoped Classical

noncomputable section

/-- A partial assignment also represents a term of a DNF.
The unassigned coordinates are exactly the absent literals. -/
abbrev Pins (I : Type*) := I → Option Bool

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

def Fits (s : Pins I) (x : Bits I) := ∀ i b, s i = some b → x i = b

def Refines (q s : Pins I) := ∀ i b, s i = some b → q i = some b

def Live (s t : Pins I) := ∃ x, Fits s x ∧ Fits t x

def upper (s : Pins I) : Bits I := fun i => (s i).getD true

theorem upper_fits (s : Pins I) : Fits s (upper s) := by
  intro i b h
  simp [upper,h]

theorem upper_zero : upper s i = false ↔ s i = some false := by
  cases h : s i with
  | none => simp [upper,h]
  | some b => cases b <;> simp [upper,h]

theorem Fits.restrict (h : Fits q x) (hs : Refines q s) : Fits s x :=
  fun i b hi => h i b (hs i b hi)

theorem Refines.refl (s : Pins I) : Refines s s := fun _ _ h => h

theorem Refines.trans {u : Pins I} (h : Refines u q) (hq : Refines q s) :
    Refines u s := fun i b hi => h i b (hq i b hi)

theorem Live.restrict (h : Live q t) (hs : Refines q s) : Live s t := by
  obtain ⟨x,hx,ht⟩ := h
  exact ⟨x,hx.restrict hs,ht⟩

theorem Live.agree (h : Live s t) {c : Bool} (hs : s i = some b) (ht : t i = some c) :
    b = c := by
  obtain ⟨x,hx,hx'⟩ := h
  exact (hx i b hs).symm.trans (hx' i c ht)

def join (s t : Pins I) : Pins I := fun i => (s i).or (t i)

theorem join_left (s t : Pins I) : Refines (join s t) s := by
  intro i b h
  simp [join,h]

theorem join_right (h : Live s t) : Refines (join s t) t := by
  intro i b hb
  cases hs : s i with
  | none => simp [join,hs,hb]
  | some c => simp [join,hs,h.agree hs hb]

theorem live_iff :
    Live s t ↔ ∀ i b c, s i = some b → t i = some c → b = c := by
  refine ⟨fun h _ _ _ hs ht => h.agree hs ht,?_⟩
  intro h
  refine ⟨upper (join s t),(upper_fits _).restrict (join_left s t),
    (upper_fits _).restrict ?_⟩
  intro i b hb
  cases hs : s i with
  | none => simp [join,hs,hb]
  | some c => simp [join,hs,h i c b hs hb]

variable [DecidableEq I]

def pin (s : Pins I) (i : I) (b : Bool) := Function.update s i (some b)

@[simp] theorem pin_here (s : Pins I) (i : I) (b : Bool) : pin s i b i = some b := by
  simp [pin]

theorem pin_there {j : I} (h : j ≠ i) : pin s i b j = s j := Function.update_of_ne h _ _

theorem refine_pin (hi : s i = none) (b : Bool) : Refines (pin s i b) s := by
  intro j c hj
  rw [pin_there (show j ≠ i by rintro rfl;rw [hj] at hi;cases hi)]
  exact hj

theorem upper_pin (hi : s i = none) : upper (pin s i true) = upper s := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [upper,hi]
  simp [upper,pin_there hj]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
