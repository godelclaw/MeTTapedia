import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceList

/-!
# One fixed panel of positions followed by an arbitrary readout
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {I O : Type*} [DecidableEq I]
/-- Complete the unseen coordinates by false. -/
def pad (s : Finset I) (x : I → Bool) (i : I) := if i ∈ s then x i else false

def panel (s : Finset I) (g : (I → Bool) → O) : Strategy I O :=
  collect g (fun _ => false) s.toList

theorem panel_run (s : Finset I) (g : (I → Bool) → O) (x : I → Bool) :
    run x (panel s g) = (s.toList,g (pad s x)) := by
  have hh : run (pad s x) (panel s g) = (s.toList,g (pad s x)) :=
    collect_spec g s.toList _ _ (by simp [pad]; aesop)
  refine Eq.trans (agree _ (pad s x) x ?_).symm hh
  intro i hi
  rw [hh] at hi
  simp [pad,show i ∈ s by simpa using hi]

@[simp] theorem panel_paid (s : Finset I) (g : (I → Bool) → O) (x : I → Bool) :
    paid (panel s g) x = s.card := by simp [paid,panel_run]

@[simp] theorem panel_answer (s : Finset I) (g : (I → Bool) → O) (x : I → Bool) :
    answer (panel s g) x = g (pad s x) := by simp [answer,panel_run]

theorem panel_exists {V : (I → Bool) → O → Prop} (s : Finset I)
    (h : ∀ x : I → Bool, ∃ a, ∀ y, (∀ i ∈ s, y i = x i) → V y a) :
    ∃ p : Strategy I O, ∀ y, V y (answer p y) ∧ (run y p).1 = s.toList := by
  choose g hg using h
  refine ⟨panel s g,fun y => ?_⟩
  rw [panel_answer,panel_run]
  exact ⟨hg _ y (by intro i hi; simp [pad,hi]),rfl⟩

/-- Reuse an arbitrary ordered history, including any repeated positions. -/
theorem ordered_panel {V : (I → Bool) → O → Prop} (l : List I)
    (h : ∀ x : I → Bool, ∃ a, ∀ y, (∀ i ∈ l.toFinset, y i = x i) → V y a) :
    ∃ p : Strategy I O, ∀ y, V y (answer p y) ∧ (run y p).1 = l := by
  choose g hg using h
  let p := collect g (fun _ => false) l
  refine ⟨p,fun y => ?_⟩
  let x := pad l.toFinset y
  have hh : run x p = (l,g x) := collect_spec g l _ _ (by simp [x,pad]; aesop)
  have he : run y p = (l,g x) := by
    refine Eq.trans (agree _ x y ?_).symm hh
    intro i hi
    rw [hh] at hi
    simp [x,pad,show i ∈ l by exact hi]
  unfold answer
  rw [he]
  exact ⟨hg _ y (by intro i hi; simp [x,pad,hi]),rfl⟩

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
